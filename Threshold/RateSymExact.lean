import Threshold.RateCoordinate

/-! Exact three-block directed fits yield exact fits on the symmetric graph over every infinite field. -/

namespace RateCut
open Finset Function
open scoped Classical
noncomputable section

namespace Frames3
open Matrix Polynomial Filter

variable {K I J L N : Type} [Field K]

variable [Fintype N] [DecidableEq N] [Fintype I] [DecidableEq I]

namespace Fitting
variable {G : Graph}
variable (E : Fitting G N I K) (hc : Fintype.card N = 3*Fintype.card I)

include hc

theorem charts (E : Fitting G N I K) : Nonempty (Input G N I K) := by
  let D (i) := (E.row i*E.col i)⁻¹ * E.row i
  have hd (i) : D i * E.col i = 1 := by
    unfold D
    rw [Matrix.mul_assoc]
    exact Matrix.nonsing_inv_mul _ (E.self i)
  choose e he hb using fun i => basis _ _ (hd i) hc
  refine ⟨fun i => Basis.chart (e i),?_⟩
  intro i j h
  rw [Basis.chart_b _ (hb j)]
  refine Basis.visible _ ?_
  intro y
  rw [he,← LinearMap.comp_apply,← Matrix.toLin'_mul]
  unfold D
  rw [Matrix.mul_assoc,E.zero i j h,Matrix.mul_zero,map_zero]
  rfl

theorem symmetrize [Infinite K] (E : Fitting G N I K) :
    Nonempty (Fitting (Mirror.graph G) N I K) := by
  obtain ⟨A⟩ := E.charts hc
  exact A.symmetric_fit

end Fitting
end Frames3

end
end RateCut
