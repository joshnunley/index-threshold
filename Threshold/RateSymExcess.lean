import Threshold.RateFields

/-! A finite length comparison, preserved over the base field up to common repetition. -/

namespace RateCut
open Finset Function
open scoped Classical
noncomputable section

namespace Frames3
open Matrix Polynomial Filter

variable {K I J L N : Type} [Field K]

open Mirror
variable {G : Graph} [Fintype N] [Fintype I] [DecidableEq I]
namespace Fitting

def pad (E : Fitting G N I K) (J : Type) [Fintype J] :
    Fitting G (N ⊕ J) I K where
  col i := fromRows (E.col i) 0
  row i := fromCols (E.row i) 0
  self i := by simpa [fromCols_mul_fromRows] using E.self i
  zero i j h := by simp [fromCols_mul_fromRows,E.zero i j h]

theorem convert (E : Fitting G N I K) :
    ∃ (N' I' : Type) (_ : Fintype N') (_ : Fintype I') (_ : DecidableEq I')
      (m : ℕ), 0 < m ∧ Fintype.card I' = Fintype.card I * m ∧
      Fintype.card N' =
        (3*Fintype.card I + 3*(Fintype.card N - 3*Fintype.card I))*m ∧
      Nonempty (Fitting (graph G) N' I' K) := by
  let s := Fintype.card I
  let n := Fintype.card N
  let P := Fin (3*s-n)
  let L := Fin (n-3*s)
  have he : Fintype.card (N ⊕ P) = 3*s + Fintype.card L := by
    simp only [Fintype.card_sum,P,L,Fintype.card_fin,s,n]
    omega
  let D := (E.pad P).extend (algebraMap K (AlgebraicClosure K))
  obtain ⟨Y⟩ := spread L he D
  obtain ⟨m,hm,hf⟩ := Y.descend
  refine ⟨((N ⊕ P) ⊕ L ⊕ L) × Fin m,I × Fin m,inferInstance,inferInstance,
    inferInstance,m,hm,?_,?_,hf⟩
  · simp
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_sum,he,
      Fintype.card_sum,show Fintype.card L = n-3*s from Fintype.card_fin _]
  congr 1
  unfold n s; omega

end Fitting

/-- Infimum of the dimensions of block fits, normalized by block width.
For symmetric side information this is the fractional Haemers bound. -/
def LinearAt (G : Graph) (K : Type) [Field K] (r : ℝ) :=
  ∀ ε : ℝ, 0 < ε →
    ∃ (N I : Type) (_ : Fintype N) (_ : Fintype I) (_ : DecidableEq I),
      0 < Fintype.card I ∧ (Fintype.card N:ℝ) ≤ (r+ε)*Fintype.card I ∧
      Nonempty (Fitting G N I K)

theorem mirror_up (p : LinearAt G K 3) : LinearAt (graph G) K 3 := by
  intro ε he
  obtain ⟨N,I,fn,fi,di,hi,hr,⟨E⟩⟩ := p (ε/3) (by positivity)
  obtain ⟨M,J,fm,fj,dj,m,hm,hc,hl,hf⟩ := E.convert
  refine ⟨M,J,fm,fj,dj,by rw [hc]; positivity,?_,hf⟩
  rw [hl,hc,Nat.cast_mul,Nat.cast_mul,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  by_cases h : 3 * Fintype.card I ≤ Fintype.card N
  · rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub h]
    push_cast
    linarith
  rw [Nat.sub_eq_zero_of_le (le_of_not_ge h),mul_zero,add_zero]
  push_cast
  linarith [mul_nonneg he.le (Nat.cast_nonneg (α:=ℝ) (Fintype.card I))]

end Frames3

end
end RateCut
