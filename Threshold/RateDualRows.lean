import Threshold.RateNormal

/-! Dual frames and a single cross-ratio matrix for each request. -/

namespace RateCut
open Finset Function
open scoped Classical
noncomputable section

namespace Frames3
open Matrix Polynomial Filter

variable {K I J L N : Type} [Field K]

variable [Fintype N] [Fintype I] [DecidableEq I]
namespace Chart
variable (S : Chart N I K) {H : Matrix N N K}

def aRow (H : Matrix N N K) := (S.gram H)⁻¹ * (S.d' H - S.last H * S.d)

def cRow (H : Matrix N N K) :=
  S.m - (S.m * S.A H) * S.aRow H - (S.m * S.D H) * S.d

def weight (H : Matrix N N K) := (S.gram H)⁻¹ * S.last H

lemma weight_eq (H : Matrix N N K) :
    S.aRow H + S.weight H * S.d = (S.gram H)⁻¹ * S.d' H := by
  rw [aRow,weight,Matrix.mul_sub,Matrix.mul_assoc _ (S.last H),sub_add_cancel]

@[simp] lemma aD (H : Matrix N N K) : S.aRow H * S.D H = 0 := by
  rw [aRow,Matrix.mul_assoc,Matrix.sub_mul,Matrix.mul_assoc,S.dD,Matrix.mul_one]
  unfold last
  simp

@[simp] lemma cD (H : Matrix N N K) : S.cRow H * S.D H = 0 := by
  rw [cRow,Matrix.sub_mul,Matrix.sub_mul,Matrix.mul_assoc _ S.d,
    Matrix.mul_assoc _ (S.aRow H),dD,aD,Matrix.mul_one,Matrix.mul_zero,sub_zero,sub_self]

variable {S}
namespace Ready
variable (h : S.Ready H)
include h

lemma aA : S.aRow H * S.A H = 1 := by
  rw [aRow,Matrix.mul_assoc,Matrix.sub_mul,Matrix.mul_assoc,S.dA,Matrix.mul_zero,sub_zero]
  exact Matrix.nonsing_inv_mul _ h.ba

lemma aC : S.aRow H * S.C H = 0 := by
  rw [aRow,Matrix.mul_assoc,Matrix.sub_mul,Matrix.mul_assoc,S.dC,
    Matrix.mul_zero,sub_zero,h.d'C,Matrix.mul_zero]

lemma cA : S.cRow H * S.A H = 0 := by
  rw [cRow,Matrix.sub_mul,Matrix.sub_mul,Matrix.mul_assoc _ S.d,
    Matrix.mul_assoc _ (S.aRow H),dA,h.aA,Matrix.mul_one,Matrix.mul_zero,sub_self,sub_zero]

lemma cC : S.cRow H * S.C H = 1 := by
  rw [cRow,Matrix.sub_mul,Matrix.sub_mul,Matrix.mul_assoc _ S.d,
    Matrix.mul_assoc _ (S.aRow H),dC,h.aC,Matrix.mul_zero,Matrix.mul_zero,sub_zero,sub_zero,mC]

lemma weight_unit : IsUnit (S.weight H).det := by
  rw [weight,Matrix.det_mul,Matrix.det_nonsing_inv,Ring.inverse_eq_inv]
  exact h.ba.inv.mul h.bd

lemma plus_unit : IsUnit (1 + S.weight H).det := by
  have he : 1 + S.weight H = (S.gram H)⁻¹ * (S.d' H * S.b) := by
    rw [show S.b = S.A H + S.D H by rw [A,sub_add_cancel],Matrix.mul_add,Matrix.mul_add]
    change 1 + S.weight H = (S.gram H)⁻¹ * S.gram H + S.weight H
    rw [Matrix.nonsing_inv_mul _ h.ba]
  rw [he,Matrix.det_mul,Matrix.det_nonsing_inv,Ring.inverse_eq_inv]
  exact h.ba.inv.mul h.bg

end Ready
end Chart
end Frames3

end
end RateCut
