import Threshold.RatePinLow

/-! Completing one dual pair to three dual pairs at any length at least three widths. -/

namespace RateCut
open Finset Function
open scoped Classical
noncomputable section

namespace Frames3
open Matrix Polynomial Filter

variable {K I J L N : Type} [Field K]

variable [Fintype N] [DecidableEq N] [Fintype I] [DecidableEq I]

open Module LinearMap

lemma more (d : Matrix I N K) (b : Matrix N I K) (h : d*b=1)
    (hc : 3*Fintype.card I ≤ Fintype.card N) :
    ∃ A : Chart N I K, A.b = b ∧ A.d = d := by
  let D := toLin' d
  let B := toLin' b
  have hi (x) : D (B x) = x := by
    change (D ∘ₗ B) x = x
    rw [show D ∘ₗ B = LinearMap.id by rw [← toLin'_mul,h,toLin'_one]]
    rfl
  have hs : LinearMap.range D = ⊤ := LinearMap.range_eq_top.mpr (fun x => ⟨_,hi x⟩)
  let R := Fin (Fintype.card N - 3*Fintype.card I) → K
  have hk : finrank K (LinearMap.ker D) = finrank K (Pair I K × R) := by
    have ht := D.finrank_range_add_finrank_ker
    rw [hs,finrank_top,finrank_pi,finrank_pi] at ht
    rw [finrank_prod,finrank_prod,finrank_pi,show finrank K R = Fintype.card N - 3*Fintype.card I by
      unfold R; rw [finrank_pi,Fintype.card_fin]]
    omega
  let g := LinearEquiv.ofFinrankEq _ _ hk
  let w : (N → K) →ₗ[K] LinearMap.ker D := LinearMap.codRestrict _
    (LinearMap.id - B ∘ₗ D) (by intro x; simp [hi])
  let L : (N → K) →ₗ[K] Pair I K := fst K _ _ ∘ₗ (g.toLinearMap ∘ₗ w)
  let S : Pair I K →ₗ[K] N → K :=
    (ker D).subtype ∘ₗ (g.symm.toLinearMap ∘ₗ inl K _ _)
  have hv (y) : D (S y) = 0 := (g.symm (y,0)).property
  have hz (y) : L (B y) = 0 := by
    have hw : w (B y) = 0 := Subtype.ext (by simp [w,hi])
    simp [L,hw]
  have hr (y) : L (S y) = y := by
    have hw : w (S y) = g.symm (y,0) := by
      apply Subtype.ext
      change S y - B (D (S y)) = S y
      rw [hv,map_zero,sub_zero]
    simp [L,hw]
  refine ⟨⟨toMatrix' (S ∘ₗ inl K _ _),toMatrix' (S ∘ₗ inr K _ _),b,
    toMatrix' (fst K _ _ ∘ₗ L),toMatrix' (snd K _ _ ∘ₗ L),d,
    ?_,?_,?_,?_,?_,?_,?_,?_,h⟩,rfl,rfl⟩ <;>
    apply toLin'.injective <;>
    simp only [toLin'_mul,toLin'_toMatrix',toLin'_one,map_zero] <;>
    apply LinearMap.ext <;> intro x <;>
    simp only [LinearMap.comp_apply,LinearMap.id_apply,LinearMap.zero_apply,hr,show toLin' d = D from rfl,
      show toLin' b = B from rfl,hz,hv] <;> rfl
end Frames3

end
end RateCut
