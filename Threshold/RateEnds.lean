import Threshold.RateBands

/-! The first and last exchanges occupy the two anchors, with two common slots. -/

namespace RateCut
open Finset Function
open scoped Classical
noncomputable section

namespace Fraction
variable {a b c d x y z n : ℕ} {V W : Type} {r : ℝ}

namespace Site
variable {I : Type}

def pair (n j : ℕ) : Set (Axis I n) := (band n j) ∪ band n (j+1)

lemma pair_card {j : ℕ} (h : j < n) : (pair (I:=I) n j).ncard = n+1 := by
  let t : Fin n := ⟨j,h⟩
  have he : pair (I:=I) n j = insert (Sum.inl (t,true)) (band n j) := by
    apply Set.Subset.antisymm
    · exact Set.union_subset (Set.subset_insert ..) (band_move t)
    apply Set.insert_subset_iff.mpr
    exact ⟨.inr (by simp [t,band_eq]),Set.subset_union_left⟩
  have ht : (band (I:=I) n j).Finite := Set.finite_range _
  rw [he,Set.ncard_insert_of_notMem (by simp [band_eq,t]) ht,band_card]

@[simp] lemma pair_out (i : I) (n j : ℕ) : Sum.inr i ∉ pair n j := by simp [pair]

lemma pair_within (S : Set I) (n j : ℕ) : Within (pair n j) S :=
  fun i h => False.elim (pair_out i _ _ h)

lemma contact (I : Type) [Finite I] (hn : 0 < n) :
    ((pair (I:=I) n 0) ∩ pair n (n-1)).ncard = 2 := by
  let A := pair (I:=I) n 0
  let B := pair (I:=I) n (n-1)
  have he : band n 0 ∪ band n n ⊆ A ∪ B := by
    intro p hp
    rcases hp with h|h
    · exact .inl (.inl h)
    right; right
    rwa [show n-1+1=n by omega]
  have hl := Set.ncard_le_ncard he
  rw [Set.ncard_union_eq band_sep,band_card,band_card] at hl
  have hu : A ∪ B ⊆ Set.range (Sum.inl : Fin n × Bool → Axis I n) := by
    rintro (p|i) h
    · exact ⟨_,rfl⟩
    simp [A,B] at h
  have hv := Set.ncard_le_ncard hu
  rw [Set.ncard_range_of_injective Sum.inl_injective] at hv
  simp only [Nat.card_eq_fintype_card,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] at hv
  have hx := Set.ncard_union_add_ncard_inter A B
  have ha : A.ncard = n+1 := pair_card hn
  have hb : B.ncard = n+1 := pair_card (by omega)
  change (A ∩ B).ncard = 2
  omega

end Site
end Fraction

end
end RateCut
