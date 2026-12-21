import Threshold.RateIsolate

/-! Reducing any integral threshold to three by successive halvings. -/

namespace RateCut
open Finset Function
open scoped Classical
noncomputable section

namespace Board

def reduce (G : Board) (n : ℕ) : Board :=
  if h : n = 0 then G
  else ((G.pad (1 - n%2)).doubleAt (n/2)).reduce (n/2)
termination_by n
decreasing_by omega

theorem reduce_iff (G : Board) (n : ℕ) :
    (G.reduce n).atMost 3 ↔ G.atMost (n+3:ℝ) := by
  induction n using Nat.strong_induction_on generalizing G with
  | h n ih =>
    rw [reduce]
    split
    · subst n; simp
    rw [ih (n/2) (by omega),doubleAt_iff]
    have he : 2 * (((n/2:ℕ):ℝ) + 2) = (n+3 : ℝ) + ((1-n%2 : ℕ):ℝ) := by
      exact_mod_cast (show 2*(n/2+2) = n+3+(1-n%2) by omega)
    rw [he,G.pad_iff _ (by positivity)]

def fromInt (G : Board) (n : ℕ) : Board :=
  (G.pad (3-n)).reduce (n-3)

theorem fromInt_iff (G : Board) (n : ℕ) :
    (G.fromInt n).atMost 3 ↔ G.atMost n := by
  rw [fromInt,reduce_iff,show ((n-3:ℕ):ℝ)+3 = (n:ℝ)+((3-n:ℕ):ℝ) by
    exact_mod_cast (show n-3+3=n+(3-n) by omega)]
  exact G.pad_iff _ (by positivity)

end Board

end
end RateCut
