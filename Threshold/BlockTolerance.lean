import Threshold.BlockTransfer

/-! A field-independent choice of contraction count from the cardinality
    of the original graph. This is the upper part of the promise. -/
namespace RateCut.Graph
open Frames3
open scoped Classical
noncomputable section

theorem uniform (G : Graph) (m b : ℕ) (hb : 0 < b)
    {u v : ℕ} (h : 2*(v+1) < u) (hc : u.Coprime (v+1)) {ε : ℝ} (he : 0 < ε) :
    ∃ j : ℕ, 0 < j ∧
      (∀ (L : Type) [Field L], LinearAt (G.board.undirected m b j u v hc) L (Goal.value u v+ε)) := by
  let d : ℝ := Fintype.card G.D
  have hd : 0 ≤ d := Nat.cast_nonneg _
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (3*(b*d)/ε) (by norm_num : (1:ℝ) < 2)
  refine ⟨j+1,Nat.succ_pos j,?_⟩
  intro L f
  have hp : LinearAt G L ((m:ℝ)/b+d) :=
    Block.from_encoder ((Board.linear_send L G.board).raise
      (show d ≤ (m:ℝ)/b+d by exact le_add_of_nonneg_left (by positivity)))
  have hh : 3*(b*d/2^(j+1)) ≤ ε := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity : (0:ℝ) < 2^(j+1)),pow_succ]
    have hy := (div_lt_iff₀ he).mp hj
    nlinarith [mul_nonneg (show (0:ℝ) ≤ 2^j by positivity) he.le]
  exact ((G.transfer m b (j+1) hb h hc).2.1 hd hp).raise (add_le_add_right hh _)

end
end RateCut.Graph
