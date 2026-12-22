import Threshold.RateCollect
import Threshold.RateSymExcess

/-! Specialization and scalar restriction preserve the normalized limiting value. -/

namespace RateCut
open Finset Function
open scoped Classical
noncomputable section

namespace Fields
open Frames3 Matrix Module

variable {G : Graph} {I N K L : Type} [Fintype N] [Fintype I] [DecidableEq I]
variable [Field K] [Field L] [Algebra K L]

lemma scalars [Module.Finite K L] (E : Fitting G N I L) :
    ∃ m : ℕ, 0 < m ∧ Nonempty (Fitting G (N × Fin m) (I × Fin m) K) := by
  let b := Module.finBasis K L
  exact ⟨Module.finrank K L,Module.finrank_pos,
    ⟨E.baseChange (Algebra.leftMulMatrix b).toRingHom⟩⟩

theorem descend (A : Fitting G N I L) :
    ∃ m : ℕ, 0 < m ∧ Nonempty (Fitting G (N × Fin m) (I × Fin m) K) := by
  obtain ⟨B,hB,⟨E⟩⟩ := (Normal.ofFit A).collect (R:=K)
  obtain ⟨P,hP⟩ := Ideal.exists_maximal B
  let _ := Ideal.Quotient.field P
  let _ := Algebra.FiniteType.quotient K P
  let _ := finite_of_finite_type_of_isJacobsonRing K (B ⧸ P)
  exact scalars (K:=K) (L:=B ⧸ P) (E.map (Ideal.Quotient.mk P)).fit


theorem lin_down {r} (p : LinearAt G L r) : LinearAt G K r := by
  intro ε he
  obtain ⟨N,I,fn,fi,di,hi,hn,⟨E⟩⟩ := p ε he
  obtain ⟨m,hm,hf⟩ := descend (K:=K) E
  refine ⟨N × Fin m,I × Fin m,inferInstance,inferInstance,inferInstance,?_,?_,hf⟩
  · rw [Fintype.card_prod,Fintype.card_fin]; positivity
  rw [Fintype.card_prod,Fintype.card_prod,Nat.cast_mul,Nat.cast_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg _)

theorem lin_up {r} (p : LinearAt G K r) : LinearAt G L r := by
  intro ε he
  obtain ⟨N,I,fn,fi,di,hi,hn,⟨E⟩⟩ := p ε he
  exact ⟨N,I,fn,fi,di,hi,hn,⟨E.extend (algebraMap K L)⟩⟩

end Fields

end
end RateCut
