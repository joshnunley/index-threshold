import Threshold.RateSymExcess

/-! Operational meaning of a fit and both directions of the symmetric transfer. -/

namespace RateCut
open Finset Function
open scoped Classical
noncomputable section

namespace Frames3
open Matrix Polynomial Filter

variable {K I J L N : Type} [Field K]

open Mirror
variable {G : Graph} [Fintype N] [Fintype I] [DecidableEq I]
namespace Fitting

def transmit (E : Fitting G N I K) (x : G.D → I → K) : N → K :=
  ∑ i, toLin' (E.col i) (x i)

variable [DecidableEq N]

def read (E : Fitting G N I K) (j : G.D) :=
  toLin' ((E.row j*E.col j)⁻¹ * E.row j)

lemma valid (E : Fitting G N I K) : Valid (single G.miss) E.transmit := by
  rintro i J hi (rfl : J=G.miss i) x y he hu
  have h : Apart (insert i (G.miss i)) x y := look_eq.mp hu
  have hz := congrArg (E.read i) he
  have ha (v) : E.read i (toLin' (E.col i) v) = v := by
    rw [read,← LinearMap.comp_apply,← Matrix.toLin'_mul,Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ (E.self i),toLin'_one]; rfl
  have hb (j) (hj : j ∈ G.miss i) (v) : E.read i (toLin' (E.col j) v) = 0 := by
    rw [read,← LinearMap.comp_apply,← Matrix.toLin'_mul,Matrix.mul_assoc,
      E.zero _ _ hj,Matrix.mul_zero,map_zero]; rfl
  unfold transmit at hz
  rw [map_sum,map_sum,← sub_eq_zero,← sum_sub_distrib,sum_eq_single i] at hz
  · rwa [ha,ha,sub_eq_zero] at hz
  · intro j _ hj
    by_cases h0 : j ∈ G.miss i
    · rw [hb _ h0,hb _ h0,sub_zero]
    rw [h j (by simp [hj,h0]),sub_self]
  simp

end Fitting

theorem LinearAt.broadcast [Finite K] {r : ℝ} (p : LinearAt G K r) : G.atMost r := by
  let _ := Fintype.ofFinite K
  intro ε he
  obtain ⟨N,I,fn,fi,di,hi,hb,⟨E⟩⟩ := p ε he
  have hk := Fintype.one_lt_card (α:=K)
  refine ⟨I → K,N → K,inferInstance,inferInstance,E.transmit,?_,E.valid,?_⟩
  · rw [Fintype.card_fun]
    exact Nat.one_lt_pow hi.ne' hk
  rw [Fintype.card_fun,Fintype.card_fun]
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < Fintype.card I by positivity)
  rw [vol_scale _ _ _ hi,vol_pow,vol_self hk,mul_one]
  exact hb

theorem transfer (G : Graph) :
    (∀ i j, i ∈ (graph G).miss j → j ∈ (graph G).miss i) ∧
    (∀ {K : Type} [Field K], LinearAt G K 3 → LinearAt (graph G) K 3) ∧
    ((graph G).atMost 3 → G.atMost 3) :=
  ⟨symmetric G,fun {_} _ => mirror_up,down G⟩

end Frames3

end
end RateCut
