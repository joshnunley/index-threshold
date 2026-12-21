import Threshold.RateShift

/-! Splitting a reduced target rational u/(v+1) above two into its integer and fractional parts. -/

namespace RateCut
open Finset Function
open scoped Classical
noncomputable section

namespace Goal
variable {u v : ℕ}

def rem (u v : ℕ) := u % (v+1)
def part (u v : ℕ) := u / (v+1)
def value (u v : ℕ) := (u:ℝ)/((v+1:ℕ):ℝ)

lemma small (u v : ℕ) : rem u v < v+1 := Nat.mod_lt _ (by omega)

lemma reduced (hc : u.Coprime (v+1)) : (rem u v).Coprime (v+1) := by
  change (u % (v+1)).gcd (v+1) = 1
  rw [← Nat.gcd_rec]
  exact hc.symm

lemma parts (u v : ℕ) : u = rem u v + (v+1)*part u v := (Nat.mod_add_div u (v+1)).symm

lemma split (u v : ℕ) :
    value u v = (part u v:ℝ) + (rem u v:ℝ)/((v+1:ℕ):ℝ) := by
  have h : (u:ℝ) = rem u v + ((v+1:ℕ):ℝ)*part u v := by exact_mod_cast parts u v
  unfold value
  rw [h,add_div,mul_div_cancel_left₀ _ (by positivity),add_comm]

lemma floor (h : 2*(v+1) < u) : 2 ≤ part u v :=
  (Nat.le_div_iff_mul_le (by omega : 0 < v+1)).mpr h.le

lemma integer (h : 2*(v+1) < u) (z : rem u v = 0) :
    value u v = 3 + ((part u v-3:ℕ):ℝ) := by
  have h1 : 3 ≤ part u v := by
    by_contra! hn
    have h2 := parts u v
    have hl := Nat.mul_le_mul_left (v+1) (show part u v ≤ 2 by omega)
    omega
  rw [split,z,Nat.cast_zero,zero_div,add_zero]
  exact_mod_cast (show part u v = 3 + (part u v-3) by omega)

lemma interior (h : 2*(v+1) < u) :
    value u v = Fraction.rate (rem u v) (v+1) + ((part u v-2:ℕ):ℝ) := by
  have ht : (part u v:ℝ) = 2+((part u v-2:ℕ):ℝ) := by
    exact_mod_cast (show part u v = 2+(part u v-2) by have := floor h; omega)
  rw [split,ht,Fraction.rate]
  ring

end Goal

end
end RateCut
