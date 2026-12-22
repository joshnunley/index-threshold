import Threshold.BlockCore
import Threshold.Undirected

/-! Quantitative transfer to the exact prepared graph used for symmetry. -/
namespace RateCut.Board
open Module
open scoped Classical
noncomputable section

variable {K : Type} [Field K] {δ : ℝ} {A : Board} {b m : ℕ}

theorem linear_compress (j : ℕ) (hδ : 0 ≤ δ) (p : Block.Rate A.game K (3+δ)) :
    Block.Rate (A.compress j).game K (3 + δ / 2^j) := by
  induction j with
  | zero => simpa [compress] using p
  | succ j ih =>
    rw [show A.compress (j+1) = (A.compress j).isolate.doubleAt 0 from
      Function.iterate_succ_apply' ..]
    have hp := linear_double (n:=0) (linear_isolate ih)
      (by unfold Half.before; norm_num; linarith [show 0 ≤ δ/2^j by positivity])
    rw [pow_succ,← div_div]
    exact hp.raise (by linarith)

theorem linear_prepared (j : ℕ) (hb : 0 < b) (hδ : 0 ≤ δ)
    (p : Block.Rate A.game K ((m:ℝ)/b+δ)) :
    Block.Rate (A.directedThree m b j).board.game K (3 + b*δ / 2^j) := by
  have hp := linear_compress j (by positivity) (linear_core hb hδ p)
  exact linear_unicast hp (by norm_num; positivity)

theorem prepared_zero (j : ℕ) (hb : 0 < b)
    (p : Block.Rate A.game K ((m:ℝ)/b)) :
    Block.Rate (A.directedThree m b j).board.game K 3 := by
  simpa using linear_prepared (A:=A) (K:=K) (m:=m) j hb (δ:=0) le_rfl (by simpa)

end
end RateCut.Board
