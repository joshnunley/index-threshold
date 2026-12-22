import Mathlib

/-! Ranks of the sums of a finite family of column spaces. -/
namespace RateCut.Block
open Module Function
open scoped Classical
noncomputable section

variable {D I K V W : Type} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [Fintype D] [Fintype I]

def cols (U : D → Submodule K V) (A : Set D) : Submodule K V :=
  A.toFinset.sup U

lemma cols_le {U : D → Submodule K V} {A : Set D} {B : Submodule K V} :
    cols U A ≤ B ↔ ∀ i ∈ A, U i ≤ B := by simp [cols,Finset.sup_le_iff]

lemma le_cols (U : D → Submodule K V) {i : D} {A : Set D} (h : i ∈ A) :
    U i ≤ cols U A := cols_le.mp le_rfl i h

lemma cols_mono (U : D → Submodule K V) {A B : Set D} (h : A ⊆ B) :
    cols U A ≤ cols U B := cols_le.mpr fun _ hi => le_cols U (h hi)

@[simp] lemma cols_empty (U : D → Submodule K V) : cols U ∅ = ⊥ := by
  simp [cols]

lemma cols_union (U : D → Submodule K V) (A B : Set D) :
    cols U (A ∪ B) = cols U A ⊔ cols U B := by
  apply le_antisymm
  · apply cols_le.mpr
    rintro i (h|h)
    · exact (le_cols U h).trans le_sup_left
    · exact (le_cols U h).trans le_sup_right
  · exact sup_le (cols_mono U Set.subset_union_left) (cols_mono U Set.subset_union_right)

lemma cols_insert (U : D → Submodule K V) (i : D) (A : Set D) :
    cols U (insert i A) = U i ⊔ cols U A := by
  apply le_antisymm
  · apply cols_le.mpr
    rintro j (rfl|h)
    · exact le_sup_left
    · exact (le_cols U h).trans le_sup_right
  · exact sup_le (le_cols U (Set.mem_insert i A)) (cols_mono U (Set.subset_insert i A))

lemma cols_map (U : D → Submodule K V) (F : V →ₗ[K] W) (A : Set D) :
    (cols U A).map F = cols (fun i => (U i).map F) A := by
  apply le_antisymm
  · rw [Submodule.map_le_iff_le_comap]
    exact cols_le.mpr fun i hi => Submodule.map_le_iff_le_comap.mp
      (le_cols (fun j => (U j).map F) hi)
  · exact cols_le.mpr fun _ hi => Submodule.map_mono (le_cols U hi)

lemma cols_image (U : D → Submodule K V) (ι : I → D) (J : Set I) :
    cols U (ι '' J) = cols (fun i => U (ι i)) J := by
  apply le_antisymm
  · apply cols_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    exact le_cols (fun j => U (ι j)) hi
  · exact cols_le.mpr fun _ hi => le_cols U (Set.mem_image_of_mem _ hi)

def dim (U : Submodule K V) : ℝ := finrank K U

lemma dim_mono [FiniteDimensional K V] {A B : Submodule K V} (h : A ≤ B) :
    dim A ≤ dim B := by
  unfold dim
  exact_mod_cast Submodule.finrank_mono h

lemma dim_sum [FiniteDimensional K V] (A B : Submodule K V) :
    dim (A ⊔ B) + dim (A ⊓ B) = dim A + dim B := by
  unfold dim
  exact_mod_cast A.finrank_sup_add_finrank_inf_eq B

end
end RateCut.Block
