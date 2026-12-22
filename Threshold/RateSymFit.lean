import Threshold.RateTransport

/-! One global symmetric fitting matrix from independent directed input charts. -/

namespace RateCut
open Finset Function
open scoped Classical
noncomputable section

namespace Frames3
open Matrix Polynomial Filter

variable {K I J L N : Type} [Field K]

open Mirror Mirror.Label
variable {G : Graph} [Fintype N] [Fintype I] [DecidableEq I]

structure Input (G : Graph) (N I K : Type) [Field K] [Fintype N] [Fintype I] [DecidableEq I] where
  site : G.D → Chart N I K
  hide : ∀ i j, j ∈ G.miss i → ∃ U V : Matrix I I K, (site j).b = (site i).p * U + (site i).q * V

/-- A block fitting matrix factored through N coordinates. The diagonal
blocks need only be invertible, since they can be normalized separately. -/
structure Fitting (G : Graph) (N I K : Type) [Field K] [Fintype N] [Fintype I] [DecidableEq I] where
  col : G.D → Matrix N I K
  row : G.D → Matrix I N K
  self : ∀ i, IsUnit (row i * col i).det
  zero : ∀ i j, j ∈ G.miss i → row i * col j = 0

namespace Input
variable (E : Input G N I K) (H : Matrix N N K) (R : G.D → Bool → Matrix I I K)

def col : Place G.D → Matrix N I K
  | .inl i => (E.site i).b
  | .inr (i,l) => (E.site i).point H (columns ((E.site i).weight H) (R i) l)

def row : Place G.D → Matrix I N K
  | .inl i => (E.site i).form H (Brow ((E.site i).weight H))
  | .inr (i,l) => (E.site i).form H (rows ((E.site i).weight H) (R i) l)

variable {H R}

lemma cross (h : ∀ i, (E.site i).Ready H) (R : G.D → Bool → Matrix I I K)
    {i j : G.D} {l : Label} (he : j ∈ hidden G i l) :
    E.row H R (pt i l) * E.col H R (old j) = 0 ∧
    E.row H R (old j) * E.col H R (pt i l) = 0 := by
  have ht : (j=i ∧ (l=c ∨ l=v)) ∨ (l=u ∧ j ∈ G.miss i) := by
    cases l <;> simp [Mirror.hidden] at he ⊢ <;> assumption
  rcases ht with ⟨rfl,hl⟩|⟨rfl,hj⟩
  · simp only [pt,old,row,col]
    rw [← (E.site j).basic H,(E.site j).transport (h j),(E.site j).transport (h j)]
    exact old_clear _ _ _ hl
  obtain ⟨U,V,hz⟩ := E.hide i j hj
  have h0 := (h i).kill U V hz
  obtain ⟨h1,h2⟩ := (E.site i).normal H (R i)
  simp only [pt,old,row,col]
  rw [h1,h2]
  exact ⟨h0.1,(E.site j).hit H _ h0.2⟩

lemma fit (h : ∀ i, (E.site i).Ready H)
    (h1 : ∀ i b, Allowed ((E.site i).weight H) (R i b))
    (h2 : ∀ i b, R i b * R i (!b) = -(E.site i).weight H) :
    Nonempty (Fitting (graph G) N I K) := by
  refine ⟨E.col H R,E.row H R,?_,?_⟩
  · rintro (i|⟨i,l⟩)
    · change IsUnit ((E.site i).form _ _ * (E.site i).b).det
      rw [← (E.site i).basic H,(E.site i).transport (h i)]
      simpa [dot,Bcol,Brow] using (h i).plus_unit
    change IsUnit ((E.site i).form _ _ * (E.site i).point _ _).det
    rw [(E.site i).transport (h i)]
    exact diagonal _ _ (h i).plus_unit (h1 i) l
  rintro (i|⟨i,l⟩) (j|⟨j,m⟩) he
  · exact False.elim (basic (G:=G) (i:=j) (j:=i) he)
  · exact (E.cross h R (across.mp (symmetric G _ _ he))).2
  · exact (E.cross h R (across.mp he)).1
  obtain ⟨rfl,hm⟩ := same.mp he
  simp only [row,col]
  rw [(E.site i).transport (h i)]
  exact edges _ _ (h2 i) hm

theorem symmetric_fit [Infinite K] (E : Input G N I K) :
    Nonempty (Fitting (graph G) N I K) := by
  obtain ⟨H,h⟩ := Chart.choose E.site
  choose R h1 h2 using fun i => factors (h i).weight_unit
  exact E.fit h h1 h2

end Input
end Frames3

end
end RateCut
