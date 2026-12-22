import Programs.Construct

/-! Effective tables for the single-receiver board and its one-copy presentation. -/
namespace RateCut.Cert.Bundle
open Primrec
open scoped Classical
noncomputable section

def requests (p : MatrixCode) : Spec :=
  (p.1, (List.range p.1).map fun j => (j,p.2.getD j []))

lemma primitive_requests : Primrec requests := by
  exact fst.pair (list_map (list_range.comp fst)
    (show Primrec₂ (fun p : MatrixCode => fun j : ℕ => (j,p.2.getD j [])) from
      snd.pair ((list_getD []).comp (snd.comp fst) snd)))

theorem requests_ok {G : Graph} {p : MatrixCode} (h : Padding.numbered G p) :
    represents G.board (requests p) := by
  obtain ⟨n,e,rfl⟩ := h
  refine ⟨e,?_⟩
  change ∀ (i : G.D) (J : Set G.D), _
  intro i J
  change ((e i).val,mask e J) ∈ (List.range n).map
    (fun j => (j,(List.ofFn (fun k => bits e (G.miss (e.symm k)))).getD j [])) ↔
    i ∉ J ∧ J = G.miss i
  rw [List.mem_map]
  have entry : (List.ofFn (fun k => bits e (G.miss (e.symm k)))).getD (e i).val [] =
      mask e (G.miss i) := by simp [bits,mask]
  constructor
  · rintro ⟨j,_,hj⟩
    obtain ⟨rfl,hv⟩ := Prod.mk.inj hj
    have he := inj_mask e (hv.symm.trans entry)
    exact ⟨he.symm ▸ G.loop i,he⟩
  rintro ⟨_,rfl⟩
  exact ⟨_,List.mem_range.mpr (e i).isLt,Prod.ext rfl entry⟩

def copyOrder {I : Type} {n : ℕ} (e : I ≃ Fin n) : (Fin 1 × I) ≃ Fin n where
  toFun x := e x.2
  invFun j := (0,e.symm j)
  left_inv := by rintro ⟨i,x⟩; simp [Subsingleton.elim i (0 : Fin 1)]
  right_inv := by intro j; simp

lemma copy_mask {A : Board} {n : ℕ} (e : A.D ≃ Fin n) (J : Set A.D) :
    mask (copyOrder e) (A.others 1 0 J) = mask e J := by
  unfold mask
  apply congrArg List.ofFn
  funext j
  apply decide_eq_decide.mpr
  change ((0 : Fin 1),e.symm j) ∈ A.others 1 0 J ↔ _
  simp [Board.others]

/-- The denominator at the source is exactly one. No larger multiplicity is used here. -/
theorem one_copy {A : Board} {c : Spec} (h : represents A c) :
    represents (A.repeatGame 1) c := by
  obtain ⟨e,he⟩ := h
  refine ⟨copyOrder e,?_⟩
  unfold exact_table
  change ∀ (x : Fin 1 × A.D) (S : Set (Fin 1 × A.D)), _
  rintro ⟨j,i⟩ S
  obtain rfl := Subsingleton.elim j (0 : Fin 1)
  let J : Set A.D := {x | ((0 : Fin 1),x) ∈ S}
  have hs : S = A.others 1 0 J := by
    ext ⟨j,x⟩
    obtain rfl := Subsingleton.elim j (0 : Fin 1)
    simp [Board.others,J]
  change ((e i).val,mask (copyOrder e) S) ∈ c.2 ↔
    ((0 : Fin 1),i) ∉ S ∧ A.Many 1 (0,i) S
  constructor
  · intro m
    rw [hs,copy_mask,he i J] at m
    rw [hs]
    exact ⟨by simp [Board.others,m.1],Board.Many.mk _ _ _ m.1 m.2⟩
  rintro ⟨_,hS⟩
  cases hS with
  | mk i K j hi hg =>
    rw [copy_mask,he]
    exact ⟨hi,hg⟩

end
end RateCut.Cert.Bundle
