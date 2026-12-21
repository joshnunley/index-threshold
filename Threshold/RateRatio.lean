import Threshold.RateVolume

/-! Rounding a smaller alphabet and controlling its normalized cost. -/

namespace RateCut
open Finset Function
open scoped Classical
noncomputable section

lemma vol_chain (q y t : ℕ) (hy : 1 < y) : vol q y * vol y t = vol q t := by
  have hz := (Real.log_pos (show (1:ℝ) < y by exact_mod_cast hy)).ne'
  unfold vol
  by_cases hq : Real.log (q:ℝ) = 0
  · simp [hq]
  field_simp

lemma ratio_split {q m : ℕ} (hq : 1 < q) (hm : 0 < m)
    {e δ : ℝ} (he : e ≤ 1) (hd : 6 * δ < e) (hs : 3 / (m:ℝ) < δ) :
    ∃ y z : ℕ, 1 < y ∧ 0 < z ∧ y*z = q^m ∧
      e - 6 * δ ≤ vol (q^m) y ∧ vol (q^m) y ≤ e - 5 * δ := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hd' : 0 < δ := lt_trans (by positivity) hs
  let t := (e - 5 * δ) * m
  have ht : 1 < t := by
    have := (div_lt_iff₀ hm').mp hs
    dsimp [t]
    nlinarith
  let j := ⌊t⌋₊
  have hlo : (j:ℝ) ≤ t := Nat.floor_le (by linarith)
  have hhi : t < (j:ℝ) + 1 := Nat.lt_floor_add_one _
  have hj : 0 < j := by
    exact_mod_cast (show (0:ℝ) < j by linarith)
  have hj' : j ≤ m := by
    apply Nat.cast_le (α:=ℝ) |>.mp
    apply hlo.trans
    exact mul_le_of_le_one_left hm'.le (by linarith)
  refine ⟨q^j,q^(m-j),Nat.one_lt_pow hj.ne' hq,pow_pos (by omega) _,
    by rw [← pow_add,Nat.add_sub_of_le hj'],?_⟩
  rw [vol_scale_pow hq hm]
  refine ⟨(le_div_iff₀ hm').mpr ?_,(div_le_iff₀ hm').mpr hlo⟩
  have := (div_lt_iff₀ hm').mp hs
  dsimp [t] at hhi
  linarith

lemma budget {n k δ ε e y x : ℝ} (hk : 0 ≤ k)
    (he : 0 < e) (hε : 0 < ε) (hd : 12 * δ < e)
    (hb : δ * (6 * k + n + 2) ≤ ε * e / 2) (hy : e - 6 * δ ≤ y)
    (hx : n - e * k ≤ n * (δ + (1-y)) + y*x + 2*δ) :
    n - k ≤ x + ε := by
  have h : e/2 ≤ y := by linarith
  have hy' : 0 < y := by linarith
  apply le_of_mul_le_mul_left _ hy'
  linarith [mul_le_mul_of_nonneg_right hy hk,mul_le_mul_of_nonneg_left h hε.le]

lemma ratio_tol {n k ε e : ℝ} (hn : 0 ≤ n) (hk : 0 ≤ k)
    (he : 0 < e) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ 12 * δ < e ∧ δ * (6 * k + n + 2) ≤ ε * e / 2 := by
  let t := 6 * k + n + 2
  have ht : 0 < t := by dsimp [t]; positivity
  refine ⟨min (e/13) (ε * e / 2 / t),by positivity,?_,?_⟩
  · linarith [min_le_left (e/13) (ε * e / 2 / t)]
  exact (le_div_iff₀ ht).mp (min_le_right _ _)

end
end RateCut
