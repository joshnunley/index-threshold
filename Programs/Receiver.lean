import Programs.Requests

/-! Effective isolate padding for groupcasts, including the first unicast
    conversion inside the reduction of the integral threshold six. -/
namespace RateCut.Cert.Bundle
open Primrec
open scoped Classical
noncomputable section

def raise (c : Spec) : Spec :=
  (c.1+1,(0,false::(List.range c.1).map (fun _ => true)) ::
    c.2.map fun x => (x.1+1,true::x.2))

lemma primitive_raise : Primrec raise := by
  have hd : Primrec (fun c : Spec => (List.range c.1).map (fun _ => true)) :=
    list_map (list_range.comp fst) (show Primrec₂
      (fun _ : Spec => fun _ : ℕ => true) from const true)
  have tl : Primrec (fun c : Spec => c.2.map fun x => (x.1+1,true::x.2)) :=
    list_map snd (show Primrec₂
      (fun _ : Spec => fun x : ℕ × Bits => (x.1+1,true::x.2)) from
      (nat_add.comp (fst.comp snd) (const 1)).pair (list_cons.comp (const true) (snd.comp snd)))
  exact (nat_add.comp fst (const 1)).pair
    (list_cons.comp ((const 0).pair (list_cons.comp (const false) hd)) tl)

variable {I : Type} {n : ℕ} (e : I ≃ Fin n)

def extend : Option I ≃ Fin (n+1) :=
  (Equiv.optionCongr e).trans (finSuccEquiv n).symm

lemma extend_zero : (extend e).symm 0 = none := by
  change e.optionCongr.symm ((finSuccEquiv n) 0) = _
  rw [finSuccEquiv_zero]
  rfl

lemma extend_succ (j : Fin n) : (extend e).symm j.succ = some (e.symm j) := by
  change e.optionCongr.symm ((finSuccEquiv n) j.succ) = _
  rw [finSuccEquiv_succ]
  rfl

lemma fresh :
    mask (extend e) {x | x ≠ none} = false :: (List.range n).map (fun _ => true) := by
  unfold mask
  rw [List.ofFn_succ]
  simp only [extend_zero,extend_succ]
  simp

lemma shifted (J : Set I) :
    mask (extend e) (insert none (some '' J)) = true :: mask e J := by
  unfold mask
  rw [List.ofFn_succ]
  simp only [extend_zero,extend_succ]
  simp

theorem raise_ok {A : Board} {c : Spec} (h : represents A c) :
    represents A.isolate (raise c) := by
  obtain ⟨f,hf⟩ := h
  refine ⟨extend f,?_⟩
  change ∀ (x : Option A.D) (S : Set (Option A.D)), _
  rintro (_|i) S
  · have hz : extend f none = 0 := (extend f).eq_symm_apply.mp
      (extend_zero f).symm
    change ((extend f none).val,mask (extend f) S) ∈ (raise c).2 ↔ none ∉ S ∧ A.More none S
    rw [hz,Fin.val_zero]
    have he : ((0:ℕ),mask (extend f) S) ∈ (raise c).2 ↔ S = {x | x ≠ none} := by
      unfold raise
      dsimp only
      rw [← fresh f]
      simp [(inj_mask (extend f)).eq_iff]
    rw [he]
    constructor
    · rintro rfl
      exact ⟨by simp,Board.More.alone⟩
    rintro ⟨_,hm⟩
    cases hm
    rfl
  have hx : extend f (some i) = (f i).succ := by
    apply (extend f).eq_symm_apply.mp
    rw [extend_succ,Equiv.symm_apply_apply]
  change ((extend f (some i)).val,mask (extend f) S) ∈ (raise c).2 ↔
    some i ∉ S ∧ A.More (some i) S
  rw [hx]
  simp only [Fin.val_succ,raise,List.mem_cons,Prod.mk.injEq,Nat.succ_ne_zero,false_and,
    false_or,List.mem_map,Prod.exists,Nat.add_right_cancel_iff]
  constructor
  · rintro ⟨j,b,hb,rfl,hm⟩
    have hb' : b.length = c.1 := by
      have he := congrArg List.length hm
      simpa [mask] using he
    obtain ⟨J,rfl⟩ := all_masks f b hb'
    have hj := (hf i J).mp hb
    obtain rfl := inj_mask (extend f) ((shifted f J).trans hm)
    exact ⟨by simp [hj.1],Board.More.old _ _ hj.1 hj.2⟩
  rintro ⟨_,hm⟩
  cases hm with
  | old i J hi hg => exact ⟨_,_,(hf i J).mpr ⟨hi,hg⟩,rfl,(shifted f J).symm⟩

def padded (j : ℕ) (c : Spec) : Spec := raise^[j] c

lemma primitive_padded : Primrec₂ padded := by
  have h := nat_rec (Primrec.id (α:=Spec))
    (show Primrec₂ (fun _ : Spec => fun t : ℕ × Spec => raise t.2)
      from primitive_raise.comp (snd.comp snd))
  apply (h.comp snd fst).of_eq
  rintro ⟨j,c⟩
  change Nat.rec c (fun _ a => raise a) j = raise^[j] c
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply'];exact congrArg raise ih

theorem padded_ok {A : Board} {c : Spec} (h : represents A c) (j : ℕ) :
    represents (A.pad j) (padded j c) := by
  unfold Board.pad padded
  induction j with
  | zero => exact h
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact raise_ok ih

/-- The graph in the first call to doubleAt in reduce 6. -/
def first (p : MatrixCode) := output 9 (padded 1 (padded 3 (requests p)))

theorem first_primitive : Primrec first :=
  primitive.comp (const 9) (primitive_padded.comp (const 1)
    (primitive_padded.comp (const 3) primitive_requests))

theorem first_ok {G : Graph} {p : MatrixCode} (h : Padding.numbered G p) :
    Padding.numbered ((((G.board.repeatGame 1).pad 3).pad (1-6%2)).unicast (2*(6/2)+3))
      (first p) :=
  correct (padded_ok (padded_ok (one_copy (requests_ok h)) 3) 1) 9

theorem compress_input {A : Board} {c : Spec} (h : represents A c) :
    Padding.numbered (A.isolate.unicast 3) (output 3 (raise c)) := correct (raise_ok h) 3

end
end RateCut.Cert.Bundle
