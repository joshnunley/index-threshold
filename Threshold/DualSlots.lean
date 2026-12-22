import Threshold.SeparateSlots
import Threshold.RateCollect

/-! Put a primal and a dual block on each old and exterior coordinate. -/
namespace RateCut.Fraction
open Matrix Frames3
open scoped Classical
noncomputable section
namespace Dual
variable {G : Graph} {N I K : Type} [Fintype N] [Fintype I] [DecidableEq I] [Field K]
    {n : ℕ} (E : Fields.Normal G N I K)

abbrev Ext (n : ℕ) := Fin n × Bool
abbrev Ambient (N I : Type) (n : ℕ) := N ⊕ Ext n × I

def col : Axis G.D n → Matrix (Ambient N I n) I K
  | .inr i => fromRows (E.col i) 0
  | .inl k => fromRows 0 (Matrix.of fun x j => if x = (k,j) then 1 else 0)

def row : Axis G.D n → Matrix I (Ambient N I n) K
  | .inr i => fromCols (E.row i) 0
  | .inl k => fromCols 0 (Matrix.of fun j x => if x = (k,j) then 1 else 0)

lemma ext_pair (k l : Ext n) (i j : I) :
    (row E (.inl k) * col E (.inl l)) i j =
      if (k,i) = (l,j) then 1 else 0 := by
  rw [row,col,fromCols_mul_fromRows,Matrix.zero_mul,zero_add,Matrix.mul_apply]
  simp [eq_comm]

lemma self (x : Axis G.D n) : row E x * col E x = 1 := by
  cases x with
  | inl k =>
    ext i j
    rw [ext_pair,Matrix.one_apply]
    simp
  | inr i => simp [row,col,fromCols_mul_fromRows,E.self]

lemma separate (x y : Axis G.D n) (h : x ≠ y)
    (hx : ∀ i j, x = .inr i → y = .inr j → j ∈ G.miss i) :
    row E x * col E y = 0 := by
  cases x with
  | inl k =>
    cases y with
    | inl l =>
      ext i j
      rw [ext_pair]
      simp [show k ≠ l from fun e => h (congrArg Sum.inl e)]
    | inr j => simp [row,col,fromCols_mul_fromRows]
  | inr i =>
    cases y with
    | inl l => simp [row,col,fromCols_mul_fromRows]
    | inr j => simp [row,col,fromCols_mul_fromRows,E.zero _ _ (hx i j rfl rfl)]

end Dual
end
end RateCut.Fraction
