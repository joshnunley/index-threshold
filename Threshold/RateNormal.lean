import Threshold.RateReady

/-! The projected normal kills all interfering columns in both orders. -/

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

@[simp] lemma dC (H : Matrix N N K) : S.d * S.C H = 0 := by
  simp [C,Matrix.mul_sub,← Matrix.mul_assoc,S.dp,S.dq]

@[simp] lemma dD (H : Matrix N N K) : S.d * S.D H = 1 := by
  have h (Z) : S.d * S.rm H Z = S.d * Z := by
    rw [rm,Matrix.mul_sub,← Matrix.mul_assoc,S.dq,Matrix.zero_mul,sub_zero]
  rw [D,Matrix.mul_sub,← Matrix.mul_assoc,top,part,h,h,S.db,S.dp,Matrix.zero_mul,sub_zero]

@[simp] lemma dA (H : Matrix N N K) : S.d * S.A H = 0 := by
  rw [A,Matrix.mul_sub,S.db,dD,sub_self]

@[simp] lemma mC (H : Matrix N N K) : S.m * S.C H = 1 := by
  rw [C,Matrix.mul_sub,← Matrix.mul_assoc,S.mq,S.mp,Matrix.zero_mul,sub_zero]

variable {S}
namespace Ready
variable (h : S.Ready H)
include h

lemma d'C : S.d' H * S.C H = 0 := by
  rw [C,Matrix.mul_sub,← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_nonsing_inv _ h.bp,one_mul,sub_self]

lemma m'D : S.m' H * S.D H = 0 := by
  have hm (Z) : S.m' H * S.rm H Z = 0 := by
    rw [rm,Matrix.mul_sub,← Matrix.mul_assoc,← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ h.qr,one_mul,sub_self]
  rw [D,Matrix.mul_sub,← Matrix.mul_assoc,top,part,hm,hm,Matrix.zero_mul,sub_zero]

lemma l'D : S.l' H * S.D H = 0 := by
  rw [D,aux,Matrix.mul_sub,← Matrix.mul_assoc,← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ h.pr,one_mul,sub_self]

lemma kill {Z : Matrix N J K} (U V : Matrix I J K) (hz : Z = S.p * U + S.q * V) :
    S.d * Z = 0 ∧ Zᵀ * H * S.D H = 0 := by
  constructor
  · rw [hz,Matrix.mul_add,← Matrix.mul_assoc,← Matrix.mul_assoc,S.dp,S.dq]
    simp
  have hp : S.pᵀ * H * S.D H = 0 := h.l'D
  have hq : S.qᵀ * H * S.D H = 0 := h.m'D
  rw [hz,Matrix.transpose_add,Matrix.transpose_mul,Matrix.transpose_mul,Matrix.add_mul,
      Matrix.add_mul,Matrix.mul_assoc Uᵀ,Matrix.mul_assoc Vᵀ,
      Matrix.mul_assoc Uᵀ,Matrix.mul_assoc Vᵀ,hp,hq]
  simp

end Ready
end Chart
end Frames3

end
end RateCut
