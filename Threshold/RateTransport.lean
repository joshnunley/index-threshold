import Threshold.RateLocalTable

/-! Placing the local rows and columns in the common ambient space. -/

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

def point (H : Matrix N N K) (v : Triple I K) : Matrix N I K :=
  S.A H * v.1 + S.C H * v.2.1 + S.D H * v.2.2

def form (H : Matrix N N K) (v : Triple I K) : Matrix I N K :=
  v.1 * S.aRow H + v.2.1 * S.cRow H + v.2.2 * S.d

lemma basic (H : Matrix N N K) : S.point H (Bcol I K) = S.b := by
  simp [point,Bcol,A]

lemma demand (H : Matrix N N K) :
    S.form H (Brow (S.weight H)) = (S.gram H)⁻¹ * S.d' H := by
  simp [form,Brow,weight_eq]

lemma transport (h : S.Ready H) (v w : Triple I K) :
    S.form H v * S.point H w = dot v w := by
  have e1 : S.aRow H * S.point H w = w.1 := by
    simp [point,Matrix.mul_add,← Matrix.mul_assoc,h.aA,h.aC]
  have e2 : S.cRow H * S.point H w = w.2.1 := by
    simp [point,Matrix.mul_add,← Matrix.mul_assoc,h.cA,h.cC]
  have e3 : S.d * S.point H w = w.2.2 := by
    simp [point,Matrix.mul_add,← Matrix.mul_assoc]
  rw [form,Matrix.add_mul,Matrix.add_mul,Matrix.mul_assoc _ (S.aRow H),
    Matrix.mul_assoc _ (S.cRow H),Matrix.mul_assoc _ S.d,e1,e2,e3]
  rfl

open Mirror Mirror.Label

lemma normal (H : Matrix N N K) (R : Bool → Matrix I I K) :
    S.form H (rows (S.weight H) R u) = S.d ∧
    S.point H (columns (S.weight H) R u) = S.D H := by
  simp [point,form,rows,columns]

lemma hit (H : Matrix N N K) (V : Matrix N J K) (h : S.d' H * V = 0) :
    S.form H (Brow (S.weight H)) * V = 0 := by
  rw [demand,Matrix.mul_assoc,h,Matrix.mul_zero]

end Chart
end Frames3

end
end RateCut
