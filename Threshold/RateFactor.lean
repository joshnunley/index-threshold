import Threshold.RateDualRows

/-! Two commuting factors with nonsingular diagonal products. -/

namespace RateCut
open Finset Function
open scoped Classical
noncomputable section

namespace Frames3
open Matrix Polynomial Filter

variable {K I J L N : Type} [Field K]

variable [Fintype I] [DecidableEq I]

structure Allowed (D R : Matrix I I K) : Prop where
  unit : IsUnit R.det
  diff : IsUnit (R-1).det
  sum : IsUnit (R+D).det
  quad : IsUnit (R*R+D).det

lemma negate {M : Matrix I I K} (h : IsUnit M.det) : IsUnit (-M).det := by
  rw [← Matrix.isUnit_iff_isUnit_det] at h ⊢
  exact h.neg

lemma flip_diff {A B : Matrix I I K} (h : IsUnit (A-B).det) : IsUnit (B-A).det :=
  neg_sub A B ▸ negate h

lemma splitunit {a b : K} (h : IsUnit (a*b)) : IsUnit a ∧ IsUnit b := by
  simpa [isUnit_iff_ne_zero,mul_ne_zero_iff] using h

lemma compound {D A B : Matrix I I K} (hd : IsUnit D.det)
    (h : A*B = -D) (h' : B*A = -D) (h1 : IsUnit (A-1).det)
    (h2 : IsUnit (A+D).det) (h3 : IsUnit (A*A+D).det) :
    Allowed D A ∧ Allowed D B := by
  have hu : IsUnit (A.det * B.det) := by rw [← Matrix.det_mul,h]; exact negate hd
  obtain ⟨ha,hb⟩ := splitunit hu
  have hv : IsUnit (1-B).det := by
    refine (splitunit (show IsUnit (A.det * _) from ?_)).2
    rw [← Matrix.det_mul,mul_sub,mul_one,h,sub_neg_eq_add]
    exact h2
  have hw : IsUnit (A-B).det := by
    refine (splitunit (show IsUnit (A.det * _) from ?_)).2
    rw [← Matrix.det_mul,mul_sub,h,sub_neg_eq_add]
    exact h3
  refine ⟨⟨ha,h1,h2,h3⟩,hb,flip_diff hv,?_,?_⟩
  · rw [show B + D = B*(1-A) by rw [mul_sub,mul_one,h',sub_neg_eq_add],Matrix.det_mul]
    exact hb.mul (flip_diff h1)
  rw [show B*B + D = B*(B-A) by rw [mul_sub,h',sub_neg_eq_add],Matrix.det_mul]
  exact hb.mul (flip_diff hw)

theorem factors [Infinite K] {D : Matrix I I K} (hd : IsUnit D.det) :
    ∃ R : Bool → Matrix I I K, (∀ b, Allowed D (R b)) ∧ ∀ b, R b * R (!b) = -D := by
  let A (t : K) := t • (1 : Matrix I I K)
  have hA : Safe 0 A := by simpa [A] using (Safe.const (s:=(0:K)) (1 : Matrix I I K)).scale (P:=X)
  have h0 : A 0 = 0 := zero_smul ..
  have h1 := (hA.sub (Safe.const 1)).generic (by rw [h0,zero_sub]; exact negate (by simp))
  have h2 := (hA.add (Safe.const D)).generic (by rwa [h0,zero_add])
  have h3 := ((hA.mul hA).add (Safe.const D)).generic (by rwa [h0,zero_mul,zero_add])
  have he : ∀ᶠ t : K in cofinite, t ≠ 0 := by simp [eventually_cofinite]
  obtain ⟨t,ht,ha,hb,hc⟩ := (he.and (h1.and (h2.and h3))).exists
  let B := t⁻¹ • (-D)
  have h : A t * B = -D := by simp [A,B,smul_smul,ht]
  have h' : B * A t = -D := by simp [A,B,smul_smul,ht]
  obtain ⟨h4,h5⟩ := compound hd h h' ha hb hc
  refine ⟨fun b => if b then B else A t,?_,?_⟩
  · intro b; cases b; exact h4; exact h5
  intro b; cases b; exact h; exact h'

end Frames3

end
end RateCut
