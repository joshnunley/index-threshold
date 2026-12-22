import Threshold.RateRationalMap

/-! Invertibility persists off a finite set, even after matrix inversions. -/

namespace RateCut
open Finset Function
open scoped Classical
noncomputable section

namespace Frames3
open Matrix Polynomial Filter

variable {K I J L N : Type} [Field K]

variable [Fintype I] [DecidableEq I]

omit [Fintype I] [DecidableEq I] in
lemma mapScale (M : Matrix I J K[X]) (p : K[X]) (t : K) :
    (p • M).map (evalRingHom t) = p.eval t • M.map (evalRingHom t) := by
  ext i j; simp

lemma evalDet (p : Matrix I I K[X]) (t : K) :
    p.det.eval t = (p.map (evalRingHom t)).det :=
  (evalRingHom t).map_det p

lemma few {p : K[X]} {s : K} (h : p.eval s ≠ 0) : ∀ᶠ t in cofinite, p.eval t ≠ 0 := by
  have hh := finite_setOfPred_isRoot (p:=p) (by intro e; simp [e] at h)
  rw [eventually_cofinite]
  simpa [IsRoot] using hh

namespace Safe
variable {s : K} {A : K → Matrix I I K}

lemma generic (h : Safe s A) (ha : IsUnit (A s).det) :
    ∀ᶠ t in cofinite, IsUnit (A t).det := by
  obtain ⟨p,d,hd,hp⟩ := h
  have hi : p.det.eval s ≠ 0 := by
    rw [evalDet,hp s hd,det_smul]
    exact mul_ne_zero (pow_ne_zero _ hd) (isUnit_iff_ne_zero.mp ha)
  filter_upwards [few hi, few hd] with t ht ht'
  rw [evalDet,hp t ht',det_smul] at ht
  exact isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul ht)

lemma inv (h : Safe s A) (ha : IsUnit (A s).det) :
    Safe s (fun t => (A t)⁻¹) := by
  obtain ⟨p,d,hd,hp⟩ := h
  have hi : p.det.eval s ≠ 0 := by
    rw [evalDet,hp s hd,det_smul]
    exact mul_ne_zero (pow_ne_zero _ hd) (isUnit_iff_ne_zero.mp ha)
  refine ⟨(d*d) • p.adjugate,d*p.det,by simpa using mul_ne_zero hd hi,?_⟩
  intro t ht
  rw [eval_mul] at ht
  have hd' := left_ne_zero_of_mul ht
  have hp' := hp t hd'
  have ht' := right_ne_zero_of_mul ht
  rw [evalDet,hp',det_smul] at ht'
  have hu := isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul ht')
  have hm : p.adjugate.map (evalRingHom t) = (p.map (evalRingHom t)).adjugate :=
    (evalRingHom t).map_adjugate p
  rw [mapScale,hm,eval_mul,eval_mul,evalDet,mul_smul,mul_smul]
  apply congrArg (d.eval t • ·)
  let M := p.map (evalRingHom t)
  have he := congrArg ((A t)⁻¹ * ·) (Matrix.mul_adjugate M)
  rw [← Matrix.mul_assoc,show M = _ from hp',Matrix.mul_smul,nonsing_inv_mul _ hu,
      Matrix.smul_mul,one_mul,Matrix.mul_smul,mul_one] at he
  rw [hp']
  exact he

end Safe
end Frames3

end
end RateCut
