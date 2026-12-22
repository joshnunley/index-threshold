import Threshold.RateSymExact

/-! A common pairing also works on prescribed subblocks of the primary columns. -/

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

/-- A chart at full width I can have an actual transmitted subblock
of width J. The projection onto the subblock is M. -/
structure Narrow (G : Graph) (N I J K : Type) [Field K] [Fintype N]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] where
  site : G.D → Chart N I K
  put : Matrix I J K
  get : Matrix J I K
  left : get * put = 1
  hide : ∀ i j, j ∈ G.miss i → ∃ U V : Matrix I J K,
    (site j).b * put = (site i).p * U + (site i).q * V

namespace Narrow
variable (E : Narrow G N I J K) (H : Matrix N N K)

def src (j : G.D) := (E.site j).b * E.put

def See (j : G.D) (T : Matrix N N K) :=
  IsUnit ((E.src j)ᵀ*T*E.src j).det

lemma freedom (j : G.D) : Flexible (E.See j) := by
  intro A B s h
  exact (((Safe.const _).mul (Safe.line (s:=s) A B)).mul (Safe.const _)).generic h

lemma possible (j : G.D) : ∃ T, E.See j T := by
  let d := E.get * (E.site j).d
  have hd : d * E.src j = 1 := by
    rw [src,← Matrix.mul_assoc,show d = E.get * (E.site j).d by rfl,
        Matrix.mul_assoc E.get,(E.site j).db,Matrix.mul_one,E.left]
  refine ⟨dᵀ*d,?_⟩
  unfold See
  rw [← Matrix.mul_assoc,← Matrix.transpose_mul,hd,Matrix.transpose_one,Matrix.one_mul,hd]
  simp

lemma shared [Infinite K] :
    ∃ T, (∀ i, (E.site i).Ready T) ∧ (∀ j, E.See j T) := by
  let P : G.D ⊕ G.D → Matrix N N K → Prop :=
    Sum.elim (fun i => (E.site i).Ready) E.See
  obtain ⟨T,h⟩ := simultaneous (P:=P)
    (by rintro (i|j); exact (E.site i).flexible; exact E.freedom j)
    (by rintro (i|j); exact (E.site i).good; exact E.possible j)
  exact ⟨T,fun i => h (.inl i),fun j => h (.inr j)⟩

end Narrow
end Frames3

end
end RateCut
