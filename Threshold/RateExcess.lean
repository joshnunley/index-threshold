import Threshold.RateNarrow

/-! Width s and length 3s+h give width s and length 3s+3h on the symmetric graph. -/

namespace RateCut
open Finset Function
open scoped Classical
noncomputable section

namespace Frames3
open Matrix Polynomial Filter

variable {K I J L N : Type} [Field K]

variable [Fintype N] [DecidableEq N] [Fintype I] [DecidableEq I]

namespace Fitting
open Mirror
variable {G : Graph} (E : Fitting G N I K) (L : Type) [Fintype L] [DecidableEq L]

def column (i : G.D) : Matrix (N ⊕ L ⊕ L) (I ⊕ L) K :=
  fromBlocks (E.col i) 0 0 (fromRows 1 0)

def decoder (i : G.D) : Matrix (I ⊕ L) (N ⊕ L ⊕ L) K :=
  fromBlocks ((E.row i * E.col i)⁻¹ * E.row i) 0 0 (fromCols 1 0)

omit [DecidableEq N] in
lemma clear (i : G.D) : E.decoder L i * E.column L i = 1 := by
  rw [decoder,column,fromBlocks_multiply,fromCols_mul_fromRows,
    Matrix.mul_assoc,Matrix.nonsing_inv_mul _ (E.self i)]
  simp [fromBlocks_one]

omit [DecidableEq N] in
lemma small {i j : G.D} (h : j ∈ G.miss i) :
    E.decoder L i * (E.column L j * (fromRows 1 0 : Matrix (I ⊕ L) I K)) = 0 := by
  rw [decoder,column,fromBlocks_mul_fromRows,fromBlocks_mul_fromRows]
  simp [Matrix.mul_assoc,E.zero i j h]

lemma restrict {e : (N → K) ≃ₗ[K] Three I K} {Z : Matrix N J K}
    [Fintype J] [DecidableEq J] (hz : ∀ y, (e (toLin' Z y)).2 = 0) :
    ∃ U V : Matrix I J K, Z = (Basis.chart e).p * U + (Basis.chart e).q * V := by
  refine ⟨LinearMap.toMatrix' (Basis.l e ∘ₗ toLin' Z),LinearMap.toMatrix' (Basis.m e ∘ₗ toLin' Z),?_⟩
  apply toLin'.injective
  simp only [Basis.chart,map_add,toLin'_mul,toLin'_toMatrix']
  apply LinearMap.ext
  intro x
  apply e.injective
  specialize hz x
  simp only [toLin'_apply] at hz
  simp [Basis.p,Basis.q,Basis.l,Basis.m]
  exact Prod.ext rfl hz

theorem adjusted (E : Fitting G N I K) (hc : Fintype.card N = 3*Fintype.card I + Fintype.card L) :
    Nonempty (Narrow G (N ⊕ L ⊕ L) (I ⊕ L) I K) := by
  have hw : Fintype.card (N ⊕ L ⊕ L) = 3*Fintype.card (I ⊕ L) := by
    simp only [Fintype.card_sum]; omega
  choose e he hb using fun i => basis _ _ (E.clear L i) hw
  refine ⟨fun i => Basis.chart (e i),fromRows 1 0,fromCols 1 0,?_,?_⟩
  · simp [fromCols_mul_fromRows]
  intro i j h
  rw [Basis.chart_b _ (hb j)]
  apply restrict
  intro y
  rw [he,← LinearMap.comp_apply,← Matrix.toLin'_mul,E.small L h,map_zero]
  rfl

theorem spread [Infinite K] (hc : Fintype.card N = 3*Fintype.card I + Fintype.card L)
    (E : Fitting G N I K) :
    Nonempty (Fitting (graph G) (N ⊕ L ⊕ L) I K) := by
  obtain ⟨A⟩ := E.adjusted L hc
  exact A.reduced

end Fitting
end Frames3

end
end RateCut
