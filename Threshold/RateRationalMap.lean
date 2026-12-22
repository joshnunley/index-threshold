import Threshold.RateMirrorLow

/-! Polynomial certificates along an affine line of matrices, with denominators nonzero at the chosen point. -/

namespace RateCut
open Finset Function
open scoped Classical
noncomputable section

namespace Frames3
open Matrix Polynomial Filter

variable {K I J L N : Type} [Field K]

def Safe (s : K) (A : K → Matrix I J K) :=
  ∃ (p : Matrix I J K[X]) (d : K[X]), d.eval s ≠ 0 ∧
    ∀ t, d.eval t ≠ 0 →
      p.map (evalRingHom t) = d.eval t • A t

namespace Safe
variable {s : K} {A B : K → Matrix I J K}

lemma const (M : Matrix I J K) : Safe s (fun _ => M) := by
  refine ⟨M.map C,1,by simp,?_⟩
  intro t _
  ext i j
  simp

lemma scale {P : K[X]} (h : Safe s A) : Safe s (fun t => P.eval t • A t) := by
  obtain ⟨p,d,hd,hp⟩ := h
  refine ⟨P • p,d,hd,?_⟩
  intro t ht
  rw [smul_comm (d.eval t),← hp t ht]
  ext i j
  simp

lemma sub (h : Safe s A) (k : Safe s B) : Safe s (fun t => A t - B t) := by
  obtain ⟨p,d,hd,hp⟩ := h
  obtain ⟨q,e,he,hq⟩ := k
  refine ⟨e • p - d • q,d*e,by simpa using mul_ne_zero hd he,?_⟩
  intro t ht
  rw [eval_mul] at ht ⊢
  have ha := hp t (left_ne_zero_of_mul ht)
  have hb := hq t (right_ne_zero_of_mul ht)
  rw [smul_sub, mul_comm, mul_smul, ← ha,mul_smul,smul_comm (e.eval t) (d.eval t),← hb]
  ext i j
  simp

lemma add (h : Safe s A) (k : Safe s B) : Safe s (fun t => A t + B t) := by
  simpa using h.sub ((const 0).sub k)

lemma line (M N : Matrix I J K) : Safe s (fun t => M + t • N) := by
  simpa using (const (s:=s) M).add ((const N).scale (P:=X))

lemma mul [Fintype J] {B : K → Matrix J L K} (h : Safe s A) (k : Safe s B) :
    Safe s (fun t => A t * B t) := by
  obtain ⟨p,d,hd,hp⟩ := h
  obtain ⟨q,e,he,hq⟩ := k
  refine ⟨p*q,d*e,by simpa using mul_ne_zero hd he,?_⟩
  intro t ht
  rw [eval_mul] at ht ⊢
  rw [Matrix.map_mul, hp t (left_ne_zero_of_mul ht),hq t (right_ne_zero_of_mul ht),
    Matrix.smul_mul,Matrix.mul_smul,mul_smul]

end Safe
end Frames3

end
end RateCut
