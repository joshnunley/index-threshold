import Threshold.RateSubblocks

/-! Edges incident to primary positions with shorter actual columns. -/

namespace RateCut
open Finset Function
open scoped Classical
noncomputable section

namespace Frames3
open Matrix Polynomial Filter

variable {K I J L N : Type} [Field K]

variable [Fintype N] [Fintype I] [DecidableEq I]

open Mirror Mirror.Label
variable [Fintype J] [DecidableEq J] {G : Graph}

namespace Narrow
variable (E : Narrow G N I J K) (H : Matrix N N K) (R : G.D → Bool → Matrix I I K)

def pin (i : G.D) (l : Label) :=
  (E.site i).point H (columns ((E.site i).weight H) (R i) l)

def out (i : G.D) (l : Label) :=
  (E.site i).form H (rows ((E.site i).weight H) (R i) l)

variable {H}

lemma cross (h : ∀ i, (E.site i).Ready H)
    {i j : G.D} {l : Label} (he : j ∈ Mirror.hidden G i l) :
    E.out H R i l * E.src j = 0 ∧ (E.src j)ᵀ*H*E.pin H R i l = 0 := by
  have ht : (j=i ∧ (l=c ∨ l=v)) ∨ (l=u ∧ j ∈ G.miss i) := by
    cases l <;> simp [Mirror.hidden] at he ⊢ <;> assumption
  rcases ht with ⟨rfl,hl⟩|⟨rfl,hj⟩
  · let S := E.site j
    let D := S.weight H
    obtain ⟨h1,h2⟩ := old_clear D (R j) l hl
    have hv : S.Ready H := h j
    have h3 : E.out H R j l * S.b = 0 := by
      change S.form H _ * S.b = _
      rw [← S.basic H,S.transport hv]; exact h1
    have h4 : S.d' H * E.pin H R j l = 0 := by
      rw [← S.transport hv,S.demand] at h2
      have h5 := congrArg ((S.gram H) * ·) h2
      simp only [← Matrix.mul_assoc,Matrix.mul_nonsing_inv _ hv.ba,Matrix.one_mul,
        Matrix.mul_zero] at h5
      exact h5
    change E.out H R j l * (S.b * E.put) = 0 ∧
      (S.b * E.put)ᵀ * H * E.pin H R j l = 0
    rw [← Matrix.mul_assoc,h3,Matrix.zero_mul,Matrix.transpose_mul,
      Matrix.mul_assoc E.putᵀ,Matrix.mul_assoc E.putᵀ]
    change 0 = (0 : Matrix I J K) ∧ E.putᵀ * (S.d' H * E.pin H R j l) = 0
    rw [h4,Matrix.mul_zero]; exact ⟨rfl,rfl⟩
  obtain ⟨U,V,hz⟩ := E.hide i j hj
  obtain ⟨h1,h2⟩ := (E.site i).normal H (R i)
  rw [out,pin,h1,h2]
  exact (h i).kill U V hz

end Narrow
end Frames3

end
end RateCut
