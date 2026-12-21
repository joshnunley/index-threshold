import Threshold.Linear

/-! A finite-width estimate that is uniform in the field. The ambient
space V here is the span of the images after the anchor quotient. -/

namespace Threshold.Repair
open RateCut Module Submodule Finset
open scoped Classical
noncomputable section
variable {I K V : Type} [Fintype I] [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {G : Game I} {e k δ s : ℝ}

theorem tolerance (he : 0 < e) (hk : 0 ≤ k) (hs : k < s) :
    ∃ δ : ℝ, 0 < δ ∧ 2*δ < e ∧ δ*(1+2*s) ≤ (s-k)*e := by
  have ps : 0 < s := hk.trans_lt hs
  let d := (s-k)*e/(1+2*s)
  have hd : 0 < d := by unfold d; exact div_pos (by positivity) (by positivity)
  have eq : d*(1+2*s) = (s-k)*e := div_mul_cancel₀ _ (by positivity)
  refine ⟨min (e/4) d,by positivity,?_,?_⟩
  · linarith only [min_le_left (e/4) d,he]
  · exact (mul_le_mul_of_nonneg_right (min_le_right _ d) (by positivity)).trans eq.le

theorem cost (U : I → Submodule K V) {t : ℕ} (pt : 0 < t)
    (ps : 0 ≤ s) (gap : 2*δ < e) (price : δ*(1+2*s) ≤ (s-k)*e)
    (size : (finrank K V:ℝ) ≤ (k*e+δ)*t)
    (width : ∀ i, (e-δ)*t ≤ (finrank K (U i):ℝ))
    (loss : ∀ i, ∑ J ∈ requests G i,
      (finrank K ↥(U i ⊓ J.toFinset.sup U : Submodule K V) : ℝ) ≤ δ*t) :
    ∃ (w : ℕ) (F : (I → Fin w → K) →ₗ[K] V), 0 < w ∧ Valid G F ∧
      (finrank K V:ℝ) / w ≤ s := by
  let w := ⌈(e-2*δ)*t⌉₊
  have tp : (0:ℝ) < t := by exact_mod_cast pt
  have pos : 0 < (e-2*δ)*t := mul_pos (sub_pos.mpr gap) tp
  have pw : 0 < w := Nat.ceil_pos.mpr pos
  have ok (i : I) : w + ∑ J ∈ requests G i,
      finrank K ↥(U i ⊓ J.toFinset.sup U : Submodule K V) ≤ finrank K (U i) := by
    let L := ∑ J ∈ requests G i, finrank K ↥(U i ⊓ J.toFinset.sup U : Submodule K V)
    have l : (L:ℝ) ≤ δ*t := by simpa [L] using loss i
    have bound : (e-2*δ)*t + (L:ℝ) ≤ finrank K (U i) := by linarith [width i]
    have small : L ≤ finrank K (U i) := by
      exact_mod_cast (show (L:ℝ) ≤ finrank K (U i) by linarith)
    have d : w ≤ finrank K (U i) - L := by
      apply Nat.ceil_le.mpr
      rw [Nat.cast_sub small]
      linarith
    change w + L ≤ _
    omega
  obtain ⟨F,hF⟩ := encoder U ok
  refine ⟨w,F,pw,hF,(div_le_iff₀ (by exact_mod_cast pw : (0:ℝ) < w)).mpr ?_⟩
  have v : (e-2*δ)*t ≤ w := Nat.le_ceil _
  have l : k*e+δ ≤ s*(e-2*δ) := by linarith
  exact size.trans ((mul_le_mul_of_nonneg_right l tp.le).trans
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left v ps))

end
end Threshold.Repair
