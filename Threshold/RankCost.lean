import Threshold.Prices
import Threshold.RankQuotient
import Threshold.RateContract

/-! Finite cost of deleting all the bad intersections, with the same
    tolerance for all fields, requests and dimensions. -/
namespace RateCut.Block
open Module Threshold.Repair
open scoped Classical
noncomputable section

variable {D I K V : Type} [Field K] [AddCommGroup V] [Module K V]
    [Fintype I] [FiniteDimensional K V]
    {G : Game I} {r e k δ η : ℝ} {t : ℕ} {b : Box D r} {T : Set D} {ι : I → D}

theorem repair_bounds (W : I → Submodule K V) (pt : 0 < t)
    (w : Payload G k e ι T b) (width : ∀ i, b.g (insert (ι i) T) = b.g T + e)
    (hη : 0 < η) (small : 6*(Fintype.card (Set I) + 1 : ℝ)*η ≤ δ)
    (near : ∀ J : Set I, |dim (cols W J) / t - (b.g (T ∪ ι '' J) - b.g T)| ≤ 2*η) :
    (∀ i, (e-δ)*t ≤ (finrank K (W i):ℝ)) ∧
    (∀ i, ∑ J ∈ requests G i,
      (finrank K ↥(W i ⊓ J.toFinset.sup W : Submodule K V) : ℝ) ≤ δ*t) := by
  have tp : 0 < (t:ℝ) := by exact_mod_cast pt
  have letter (i : I) : |dim (W i) / t - e| ≤ 2*η := by
    have hi := near {i}
    rw [Set.image_singleton,Set.union_singleton,show ({i}:Set I) = insert i ∅ by ext; simp,cols_insert,cols_empty,sup_bot_eq,
      width i,add_sub_cancel_left] at hi
    exact hi
  have loss (i : I) (J : Set I) (hj : J ∈ requests G i) :
      dim (W i ⊓ cols W J) ≤ 6*η*t := by
    obtain ⟨hi,hg⟩ := (Finset.mem_filter.mp hj).2
    have h0 := (abs_le.mp (letter i)).2
    have h1 := (abs_le.mp (near J)).2
    have h2 := (abs_le.mp (near (insert i J))).1
    rw [Set.image_insert_eq,show T ∪ insert (ι i) (ι '' J) =
      insert (ι i) (T ∪ ι '' J) by grind,cols_insert] at h2
    have hh := congrArg (fun x : ℝ => x / t) (dim_sum (W i) (cols W J))
    rw [add_div,add_div] at hh
    apply (div_le_iff₀ tp).mp
    linarith only [h0,h1,h2,hh,w.inc i J hi hg]
  constructor
  · intro i
    change (e-δ)*t ≤ dim (W i)
    apply (le_div_iff₀ tp).mp
    have hc : 0 ≤ (Fintype.card (Set I):ℝ)*η := by positivity
    linarith only [small,hc,hη,(abs_le.mp (letter i)).1]
  intro i
  have hc : ((requests G i).card:ℝ) ≤ Fintype.card (Set I) := by
    exact_mod_cast Finset.card_le_univ (requests G i)
  calc
    _ ≤ ∑ _J ∈ requests G i, 6*η*t := Finset.sum_le_sum (loss i)
    _ = (requests G i).card * (6*η*t) := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ δ*t := by
      rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ tp.le
      linarith only [small,mul_le_mul_of_nonneg_right hc hη.le,hη]

end
end RateCut.Block
