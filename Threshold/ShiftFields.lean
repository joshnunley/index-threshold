import Threshold.UndirectedRate

/-! Add one unknown vertex and one output block over the original field. -/
namespace RateCut.Frames3
open Matrix
open scoped Classical
noncomputable section

variable {G : Graph} {N I K : Type} [Fintype N] [Fintype I] [DecidableEq I] [Field K]

namespace Fitting
variable (E : Fitting G N I K)

def extraC : Option G.D → Matrix (N ⊕ I) I K
  | none => fromRows 0 1
  | some i => fromRows (E.col i) 0

def extraR : Option G.D → Matrix I (N ⊕ I) K
  | none => fromCols 0 1
  | some i => fromCols (E.row i) 0

def plus : Fitting G.plus (N ⊕ I) I K where
  col := E.extraC
  row := E.extraR
  self := by
    rintro (_|i) <;> simp [extraC,extraR,fromCols_mul_fromRows]
    exact (E.self i).ne_zero
  zero := by
    change ∀ i j, j ∈ G.extra i → E.extraR i * E.extraC j = 0
    rintro (_|i) (_|j) <;> simp [Graph.extra,extraC,extraR,fromCols_mul_fromRows]
    exact E.zero i j

end Fitting

variable {r : ℝ}

theorem LinearAt.plus (p : LinearAt G K r) : LinearAt G.plus K (r+1) := by
  intro ε he
  obtain ⟨N,I,fn,fi,di,hi,hr,⟨E⟩⟩ := p ε he
  refine ⟨N ⊕ I,I,inferInstance,fi,di,hi,?_,⟨E.plus⟩⟩
  rw [Fintype.card_sum,Nat.cast_add]
  linarith

theorem LinearAt.shift (p : LinearAt G K r) (j : ℕ) : LinearAt (G.shift j) K (r+j) := by
  induction j with
  | zero => simpa [Graph.shift]
  | succ j ih =>
    rw [show G.shift (j+1) = (G.shift j).plus from Function.iterate_succ_apply' ..,
      Nat.cast_succ,← add_assoc]
    exact ih.plus

end
end RateCut.Frames3
