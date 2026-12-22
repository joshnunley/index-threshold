import Threshold.RateGeneric

/-! Choosing a single matrix subject to finitely many generic constraints. -/

namespace RateCut
open Finset Function
open scoped Classical
noncomputable section

namespace Frames3
open Matrix Polynomial Filter

variable {K I J L N : Type} [Field K]

def Flexible (P : Matrix I J K → Prop) :=
  ∀ (M N : Matrix I J K) (s : K), P (M + s • N) →
    ∀ᶠ t : K in cofinite, P (M + t • N)

theorem simultaneous [Infinite K] [Fintype L] {P : L → Matrix I J K → Prop}
    (h : ∀ i, Flexible (P i)) (e : ∀ i, ∃ M, P i M) :
    ∃ M, ∀ i, P i M := by
  suffices ∀ S : Finset L, ∃ M, ∀ i ∈ S, P i M by simpa using this univ
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert i S _ ih =>
    obtain ⟨M,hM⟩ := ih
    obtain ⟨N,hN⟩ := e i
    have hu (j : L) : ∀ᶠ t : K in cofinite, j ∈ insert i S → P j (M+t • (N-M)) := by
      by_cases hj : j ∈ insert i S
      · suffices ∀ᶠ t : K in cofinite, P j (M+t • (N-M)) by simpa [hj] using this
        rcases mem_insert.mp hj with rfl|hj
        · exact h _ _ _ 1 (by simpa using hN)
        exact h _ _ _ 0 (by simpa using hM j hj)
      simp [hj]
    obtain ⟨t,ht⟩ := (eventually_all.mpr hu).exists
    exact ⟨_,ht⟩

end Frames3

end
end RateCut
