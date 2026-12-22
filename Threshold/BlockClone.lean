import Threshold.BlockMask
import Threshold.BlockHalf
import Threshold.RateBoard

/-! Pad once to the exact maximum, then compute the two-threshold estimate. -/
namespace RateCut
open Module
open scoped Classical
noncomputable section

variable {I K : Type} [Fintype I] [Field K] {r : ℝ}

theorem Block.Rate.clones {G : Game I} (p : Block.Rate G K r) (proper : Proper G)
    {k : ℕ} (hr : (k:ℝ)+1 ≤ r) : Block.Rate (Clones.game G k) K r := by
  intro ε he
  obtain ⟨X,Y,ax,mx,fx,ay,my,fy,F,hx,hf,hs⟩ := p ε he
  let d := (k+1)*finrank K X - finrank K Y
  let Z := Y × (Fin d → K)
  let A := F.prod (0 : (I → X) →ₗ[K] (Fin d → K))
  have hA : Valid G A := by
    intro i J hi hg x y hxy h
    exact hf i J hi hg x y (congrArg Prod.fst hxy) h
  have dim : finrank K Z = max (finrank K Y) ((k+1)*finrank K X) := by
    rw [finrank_prod,finrank_pi,Fintype.card_fin]
    unfold d
    omega
  obtain ⟨B,hB⟩ := Clones.linear_aux proper hA ((le_max_right ..).trans_eq dim.symm)
  refine ⟨X,Z,ax,mx,fx,inferInstance,inferInstance,inferInstance,B,hx,hB,?_⟩
  rw [dim,Nat.cast_max]
  apply max_le hs
  push_cast
  exact mul_le_mul_of_nonneg_right (hr.trans (le_add_of_nonneg_right he.le)) (Nat.cast_nonneg _)

namespace Board
variable {A : Board}

theorem linear_unicast (p : Block.Rate A.game K r) {k : ℕ} (hr : (k:ℝ)+1 ≤ r) :
    Block.Rate (A.unicast k).board.game K r := p.clones A.ok hr

theorem linear_double (p : Block.Rate A.game K r) {n : ℕ} (hr : Half.before n ≤ r) :
    Block.Rate (A.doubleAt n).game K (1+r/2) := by
  have h := A.unicast_frame (2*n+3)
  rw [show 2*n+3+1 = 2*(n+2) by omega] at h
  refine Half.linear h (linear_unicast p ?_)
  unfold Half.before at hr
  push_cast
  linarith

end Board
end
end RateCut
