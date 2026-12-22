import Threshold.RateMixed

/-! Restriction to a common transmitted width preserves a fit. -/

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

def correction (i : G.D) (l : Label) :=
  E.get * (E.out H R i l * E.pin H R i l)⁻¹

def col : Place G.D → Matrix N J K
  | .inl i => E.src i
  | .inr (i,l) => E.pin H R i l * E.put

def row : Place G.D → Matrix J N K
  | .inl i => (E.src i)ᵀ*H
  | .inr (i,l) => E.correction H R i l * E.out H R i l

lemma reduced [Infinite K] (E : Narrow G N I J K) :
    Nonempty (Fitting (graph G) N J K) := by
  obtain ⟨T,h,hT⟩ := E.shared
  choose W hw hx using fun i => factors (h i).weight_unit
  refine ⟨E.col T W,E.row T W,?_,?_⟩
  · rintro (i|⟨i,l⟩)
    · exact hT i
    have he : IsUnit (E.out T W i l * E.pin T W i l).det := by
      rw [out,pin,(E.site i).transport (h i)]
      exact diagonal _ _ (h i).plus_unit (hw i) l
    rw [row,col,correction,← Matrix.mul_assoc,Matrix.mul_assoc _ (E.out T W i l),
      Matrix.mul_assoc E.get,Matrix.nonsing_inv_mul _ he,Matrix.mul_one,E.left]
    simp
  rintro (i|⟨i,l⟩) (j|⟨j,m⟩) he
  · exact False.elim (basic (G:=G) (i:=j) (j:=i) he)
  · have ha := (E.cross W h (across.mp (symmetric G _ _ he))).2
    rw [row,col,← Matrix.mul_assoc,ha,Matrix.zero_mul]
  · have ha := (E.cross W h (across.mp he)).1
    rw [row,col,Matrix.mul_assoc,ha,Matrix.mul_zero]
  obtain ⟨rfl,hm⟩ := same.mp he
  have ha : E.out T W i l * E.pin T W i m = 0 := by
    rw [out,pin,(E.site i).transport (h i)]
    exact edges _ _ (hx i) hm
  rw [row,col,← Matrix.mul_assoc,Matrix.mul_assoc _ (E.out T W i l),ha,
    Matrix.mul_zero,Matrix.zero_mul]

end Narrow
end Frames3

end
end RateCut
