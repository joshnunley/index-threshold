import Edge.Perm

/-! Finite permutation errors in counting units, invariant by common translations. -/
namespace RateCut.Source
open Equiv
open scoped Classical
noncomputable section

variable {I : Type} [Fintype I] {a b c : Perm I} {δ γ : ℝ}

def Close (a b : Perm I) (δ : ℝ) := ((err a b).card:ℝ) ≤ δ

lemma Close.refl (a : Perm I) (h : 0 ≤ δ) : Close a a δ := by
  simpa [Close,err] using h

lemma Close.symm (h : Close a b δ) : Close b a δ := by
  have he : err b a = err a b := by ext; simp [err,ne_comm]
  unfold Close
  rwa [he]

lemma Close.weaken (h : Close a b δ) (e : δ ≤ γ) : Close a b γ :=
  le_trans (show ((err a b).card:ℝ) ≤ δ from h) e

lemma Close.trans (h : Close a b δ) (k : Close b c γ) : Close a c (δ+γ) := by
  have s : err a c ⊆ err a b ∪ err b c := by
    simp only [Finset.subset_iff,err,Finset.mem_filter,Finset.mem_union]
    grind
  have i := (Finset.card_le_card s).trans (Finset.card_union_le _ _)
  unfold Close at *
  exact le_trans (by exact_mod_cast i : ((err a c).card:ℝ) ≤
    (err a b).card + ((err b c).card:ℝ)) (add_le_add h k)

lemma Close.pre (h : Close a b δ) (c : Perm I) : Close (c*a) (c*b) δ := by
  have e : err (c*a) (c*b) = err a b := by ext; simp [err]
  unfold Close
  rwa [e]

lemma Close.post (h : Close a b δ) (c : Perm I) : Close (a*c) (b*c) δ := by
  have e : (err (a*c) (b*c)).card ≤ (err a b).card := by
    apply Finset.card_le_card_of_injOn c
    · intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
    exact c.injective.injOn
  unfold Close at *
  exact (Nat.cast_le.mpr e).trans h

lemma Close.mul {x y : Perm I} (h : Close a b δ) (k : Close x y γ) :
    Close (a*x) (b*y) (δ+γ) := (h.post x).trans (k.pre b)

lemma Close.inv (h : Close (a*b) 1 δ) : Close a⁻¹ b δ := by
  simpa using h.symm.pre a⁻¹

lemma Close.free (h : Close a b δ) (k : ((fixed b).card:ℝ) ≤ γ) :
    ((fixed a).card:ℝ) ≤ δ+γ := by
  have s : fixed a ⊆ err a b ∪ fixed b := by
    simp only [Finset.subset_iff,err,fixed,Finset.mem_filter,Finset.mem_union]
    grind
  have i := (Finset.card_le_card s).trans (Finset.card_union_le _ _)
  unfold Close at h
  exact le_trans (by exact_mod_cast i : ((fixed a).card:ℝ) ≤
    (err a b).card + ((fixed b).card:ℝ)) (add_le_add h k)

end
end RateCut.Source
