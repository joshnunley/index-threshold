import LP.Codes

/-! Computing the isolate padding used in both final threshold graphs. -/
namespace RateCut.Cert.Padding
open Primrec
open scoped Classical
noncomputable section

def step (p : MatrixCode) : MatrixCode :=
  (p.1+1, (false :: (List.range p.1).map (fun _ => true)) ::
    p.2.map (fun row => true :: row))

def pad (j : ℕ) (p : MatrixCode) := step^[j] p

theorem primitive_step : Primrec step := by
  have head : Primrec (fun p : MatrixCode => (List.range p.1).map (fun _ => true)) :=
    list_map (list_range.comp fst) (show Primrec₂ (fun _ : MatrixCode => fun _ : ℕ => true)
      from const true)
  have tail : Primrec (fun p : MatrixCode => p.2.map (fun row => true::row)) :=
    list_map snd (show Primrec₂ (fun _ : MatrixCode => fun row : Bits => true::row)
      from list_cons.comp (const true) snd)
  exact (nat_add.comp fst (const 1)).pair
    (list_cons.comp (list_cons.comp (const false) head) tail)

theorem primitive_pad : Primrec₂ pad := by
  have h := nat_rec (Primrec.id (α:=MatrixCode))
    (show Primrec₂ (fun _ : MatrixCode => fun t : ℕ × MatrixCode => step t.2)
      from primitive_step.comp (snd.comp snd))
  apply (h.comp snd fst).of_eq
  intro x
  obtain ⟨j,p⟩ := x
  change Nat.rec p (fun _ a => step a) j = step^[j] p
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply'];exact congrArg step ih

variable {G : Graph} {n : ℕ} (e : G.D ≃ Fin n)

def numbering : G.plus.D ≃ Fin (n+1) :=
  (Equiv.optionCongr e).trans (finSuccEquiv n).symm

lemma initial : (numbering e).symm 0 = (none : Option G.D) := by
  change e.optionCongr.symm ((finSuccEquiv n) 0) = _
  rw [finSuccEquiv_zero]
  rfl

lemma later (i : Fin n) : (numbering e).symm i.succ = some (e.symm i) := by
  change e.optionCongr.symm ((finSuccEquiv n) i.succ) = _
  rw [finSuccEquiv_succ]
  rfl

lemma new_row :
    bits (numbering e) (G.plus.miss none) = false :: (List.range n).map (fun _ => true) := by
  unfold bits
  rw [List.ofFn_succ]
  simp only [initial,later]
  have hn : (none : Option G.D) ∉ G.plus.miss none := G.plus.loop none
  have hs (j : Fin n) : some (e.symm j) ∈ G.plus.miss none := Option.some_ne_none _
  simp
  refine ⟨hn,?_⟩
  rw [← List.ofFn_const]
  apply congrArg List.ofFn
  funext j
  exact decide_eq_true (hs j)

lemma old_row (i : Fin n) :
    bits (numbering e) (G.plus.miss (some (e.symm i))) =
      true :: bits e (G.miss (e.symm i)) := by
  unfold bits
  rw [List.ofFn_succ]
  simp only [initial,later]
  have hn : (none : Option G.D) ∈ G.plus.miss (some (e.symm i)) := Set.mem_insert _ _
  have hs (j : Fin n) : some (e.symm j) ∈ G.plus.miss (some (e.symm i)) ↔
      e.symm j ∈ G.miss (e.symm i) := by
    change some _ ∈ insert (none : Option G.D) (some '' G.miss (e.symm i)) ↔ _
    simp
  simp
  refine ⟨hn,?_⟩
  funext j
  exact decide_eq_decide.mpr (hs j)

theorem step_correct :
    step (matrix G e) = matrix G.plus (numbering e) := by
  unfold step matrix
  dsimp only
  rw [List.map_ofFn,List.ofFn_succ (n:=n)]
  simp only [initial,later]
  congr 2
  · exact (new_row e).symm
  apply congrArg List.ofFn
  funext i
  exact (old_row e i).symm

def numbered (G : Graph) (p : MatrixCode) :=
  ∃ m : ℕ, ∃ f : G.D ≃ Fin m, p = matrix G f

theorem correct (G : Graph) (p : MatrixCode) (hp : numbered G p) (j : ℕ) :
    numbered (G.shift j) (pad j p) := by
  induction j with
  | zero => exact hp
  | succ j ih =>
    rw [show G.shift (j+1) = (G.shift j).plus from Function.iterate_succ_apply' ..,
        show pad (j+1) p = step (pad j p) from Function.iterate_succ_apply' ..]
    obtain ⟨m,f,hf⟩ := ih
    rw [hf]
    exact ⟨_,numbering f,step_correct f⟩

theorem produce {X : ℕ → Graph} {j : ℕ → ℕ} {p : ℕ → MatrixCode}
    (hp : Computable p) (hx : ∀ i, numbered (X i) (p i)) (hj : Computable j) :
    ∃ q : ℕ → ℕ, Computable q ∧ ∀ i, numbered ((X i).shift (j i)) (read (q i)) := by
  refine ⟨_,Computable.encode.comp (primitive_pad.to_comp.comp hj hp),fun i => ?_⟩
  simpa only [read,Encodable.encodek,Option.getD_some] using correct _ _ (hx i) (j i)

end
end RateCut.Cert.Padding
