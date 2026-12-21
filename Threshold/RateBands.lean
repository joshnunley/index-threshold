import Threshold.RateArrange

/-! Coordinate lists at consecutive positions exchange a single symbol. -/

namespace RateCut
open Finset Function
open scoped Classical
noncomputable section

namespace Fraction
variable {a b c d x y z n : ℕ} {V W : Type} {r : ℝ}

namespace Site
variable {I : Type}

def band (n j : ℕ) : Set (Axis I n) :=
  Set.range (fun i : Fin n => Sum.inl (i,decide (i.val < j)))

lemma band_eq {j : ℕ} {i : Fin n} {t : Bool} :
    (Sum.inl (i,t) : Axis I n) ∈ band n j ↔ t = decide (i.val < j) := by
  simp [band,Set.mem_range,eq_comm]

@[simp] lemma outside (i : I) (j : ℕ) : Sum.inr i ∉ band n j := by
  simp [band,Set.mem_range]

lemma band_card (n j : ℕ) : (band (I:=I) n j).ncard = n := by
  rw [band,Set.ncard_range_of_injective]
  · simp
  exact fun _ _ h => (Prod.mk.inj (Sum.inl.inj h)).1

lemma band_sep : Disjoint (band (I:=I) n 0) (band n n) := by
  rw [Set.disjoint_left]
  rintro _ ⟨j,rfl⟩ h
  simp [band_eq,j.isLt] at h

lemma band_move (j : Fin n) :
    band (I:=I) n (j.val+1) ⊆ insert (Sum.inl (j,true)) (band n j.val) := by
  rintro _ ⟨k,rfl⟩
  by_cases h : k = j
  · subst k
    simp
  right
  rw [band_eq]
  simp [show k.val < j.val+1 ↔ k.val < j.val by omega]

def block (i : I) (n j : ℕ) : Set (Axis I n) := insert (Sum.inr i) (band n j)

@[simp] lemma block_card (i : I) (n j : ℕ) : (block i n j).ncard = n+1 := by
  have h := Set.finite_range (fun p : Fin n => (Sum.inl (p,decide (p.val < j)) : Axis I n))
  rw [block,Set.ncard_insert_of_notMem (outside _ _) h,band_card]

@[simp] lemma block_mem {i k : I} {j : ℕ} :
    Sum.inr k ∈ block i n j ↔ k = i := by simp [block]

lemma block_within {i : I} {S : Set I} (hi : i ∈ S) (n j : ℕ) : Within (block i n j) S :=
  fun _ h => (block_mem.mp h).symm ▸ hi

lemma block_sep {i j : I} (h : i ≠ j) : Disjoint (block i n n) (block j n 0) := by
  rw [Set.disjoint_left]
  rintro p (rfl|hp) hq
  · exact h (block_mem.mp hq)
  rcases hq with hq|hq
  · subst p; exact outside _ _ hp
  exact Set.disjoint_left.mp band_sep hq hp

end Site
end Fraction

end
end RateCut
