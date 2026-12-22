import Threshold.RateSymFit

/-! A local three-block coordinate system from a full-rank decoder. -/

namespace RateCut
open Finset Function
open scoped Classical
noncomputable section

namespace Frames3
open Matrix Polynomial Filter

variable {K I J L N : Type} [Field K]

variable [Fintype N] [DecidableEq N] [Fintype I] [DecidableEq I]

open Module
abbrev Pair (I K : Type) := (I → K) × (I → K)
abbrev Three (I K : Type) := Pair I K × (I → K)

lemma basis (d : Matrix I N K) (b : Matrix N I K) (h : d*b=1)
    (hc : Fintype.card N = 3*Fintype.card I) :
    ∃ e : (N → K) ≃ₗ[K] Three I K, (∀ x, (e x).2 = toLin' d x) ∧
      ∀ y, e (toLin' b y) = (0,y) := by
  let D := toLin' d
  let B := toLin' b
  have hi (x) : D (B x) = x := by
    change (D ∘ₗ B) x = x
    rw [show D ∘ₗ B = LinearMap.id by rw [← toLin'_mul,h,toLin'_one]]
    rfl
  have hs : LinearMap.range D = ⊤ := LinearMap.range_eq_top.mpr (fun x => ⟨_,hi x⟩)
  have hk : finrank K (LinearMap.ker D) = finrank K (Pair I K) := by
    have ht := D.finrank_range_add_finrank_ker
    rw [hs,finrank_top,finrank_pi,finrank_pi] at ht
    rw [finrank_prod,finrank_pi]
    omega
  let g := LinearEquiv.ofFinrankEq _ _ hk
  let w : (N → K) →ₗ[K] LinearMap.ker D := LinearMap.codRestrict _
    (LinearMap.id - B ∘ₗ D) (by intro x; simp [hi])
  have hw (x) : (w x).val = x - B (D x) := rfl
  let e : (N → K) ≃ₗ[K] Three I K :=
    { toFun := fun x => (g (w x),D x)
      invFun := fun y => (g.symm y.1).val + B y.2
      left_inv := by
        intro x
        simp [hw]
      right_inv := by
        rintro ⟨v,y⟩
        have ht : D (g.symm v).val = 0 := (g.symm v).property
        have hz : w ((g.symm v).val+B y) = g.symm v := Subtype.ext (by simp [hw,hi,ht])
        simp only [hz,LinearEquiv.apply_symm_apply,map_add,hi,ht,zero_add]
      map_add' := by intros; simp
      map_smul' := by intros; simp }
  refine ⟨e,fun _ => rfl,?_⟩
  intro y
  have hz : w (B y) = 0 := Subtype.ext (by simp [hw,hi])
  change (g (w (B y)),D (B y)) = _
  rw [hz,map_zero,hi]

end Frames3

end
end RateCut
