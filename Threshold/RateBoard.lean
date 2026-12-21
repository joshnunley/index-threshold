import Threshold.RateDecode

/-! Combining the transformations into explicit directed graphs. -/

namespace RateCut
open Finset Function
open scoped Classical
noncomputable section

/-- Arbitrarily many receivers per message, with at least one for each. -/
structure Board where
  D : Type
  [fin : Fintype D]
  game : Game D
  ok : Proper game

/-- A loopless missing-side-information graph with one receiver per message. -/
structure Graph where
  D : Type
  [fin : Fintype D]
  miss : D → Set D
  loop : ∀ i, i ∉ miss i

attribute [instance] Board.fin Graph.fin

def Graph.board (H : Graph) : Board :=
  ⟨H.D,single H.miss,fun i => ⟨_,H.loop i,rfl⟩⟩

def Board.atMost (G : Board) := Broadcast G.game
def Graph.atMost (H : Graph) := Broadcast (single H.miss)

def Board.unicast (G : Board) (k : ℕ) : Graph :=
  ⟨Clones.Pos G.D k,Clones.miss G.game k, Clones.noLoop G.game⟩

theorem Board.unicast_iff (G : Board) (k : ℕ) :
    (G.unicast k).atMost (k+1:ℝ) ↔ G.atMost (k+1:ℝ) := Clones.equiv G.ok

theorem Board.unicast_frame (G : Board) (k : ℕ) :
    Framed (G.unicast k).board.game (k+1) := Clones.frame _ _

def Board.doubleAt (G : Board) (n : ℕ) : Board :=
  let P := (G.unicast (2*n+3)).board
  ⟨Half.Wire P.D n, Half.Want P.game n, Half.proper _ _⟩

theorem Board.doubleAt_iff (G : Board) (n : ℕ) :
    (G.doubleAt n).atMost (n+3:ℝ) ↔ G.atMost (2*((n:ℝ)+2)) := by
  have h := G.unicast_iff (2*n+3)
  rw [show ((2*n+3:ℕ):ℝ)+1 = Half.before n by unfold Half.before; push_cast; ring] at h
  refine Iff.intro (fun p => h.mp (Half.down (n:=n) (G:=(G.unicast (2*n+3)).board.game) p)) ?_
  have hf := G.unicast_frame (2*n+3)
  rw [show 2*n+3+1 = 2*(n+2) by omega] at hf
  exact fun p => Half.up hf (h.mpr p)

def Board.sixToThree (G : Board) : Graph := ((G.doubleAt 1).doubleAt 0).unicast 2

theorem Board.sixToThree_iff (G : Board) :
    G.sixToThree.atMost 3 ↔ G.atMost 6 := by
  have h1 := G.doubleAt_iff 1
  have h2 := (G.doubleAt 1).doubleAt_iff 0
  have h3 := ((G.doubleAt 1).doubleAt 0).unicast_iff 2
  norm_num at h1 h2 h3
  exact h3.trans (h2.trans h1)

end
end RateCut
