import Threshold.RateBasis

/-! Every interference block is the sum of two coordinate components. -/

namespace RateCut
open Finset Function
open scoped Classical
noncomputable section

namespace Frames3
open Matrix Polynomial Filter

variable {K I J L N : Type} [Field K]

variable [Fintype N] [DecidableEq N] [Fintype I] [DecidableEq I]

namespace Basis
open LinearMap
variable (e : (N → K) ≃ₗ[K] Three I K)

def p : (I → K) →ₗ[K] N → K :=
  e.symm.toLinearMap ∘ₗ (inl K _ _ ∘ₗ inl K _ _)
def q : (I → K) →ₗ[K] N → K :=
  e.symm.toLinearMap ∘ₗ (inl K _ _ ∘ₗ inr K _ _)
def b : (I → K) →ₗ[K] N → K :=
  e.symm.toLinearMap ∘ₗ inr K _ _
def l : (N → K) →ₗ[K] I → K :=
  fst K _ _ ∘ₗ (fst K _ _ ∘ₗ e.toLinearMap)
def m : (N → K) →ₗ[K] I → K :=
  snd K _ _ ∘ₗ (fst K _ _ ∘ₗ e.toLinearMap)
def d : (N → K) →ₗ[K] I → K :=
  snd K _ _ ∘ₗ e.toLinearMap

def chart : Chart N I K where
  p := toMatrix' (p e)
  q := toMatrix' (q e)
  b := toMatrix' (b e)
  l := toMatrix' (l e)
  m := toMatrix' (m e)
  d := toMatrix' (d e)
  lp := by
    apply toLin'.injective
    simp only [toLin'_mul,toLin'_toMatrix',toLin'_one]
    apply LinearMap.ext
    intro x
    simp [p,l,LinearMap.comp_assoc]
  lq := by
    apply toLin'.injective
    simp only [toLin'_mul,toLin'_toMatrix',map_zero]
    apply LinearMap.ext
    intro x
    simp [q,l,LinearMap.comp_assoc]
  lb := by
    apply toLin'.injective
    simp only [toLin'_mul,toLin'_toMatrix',map_zero]
    apply LinearMap.ext
    intro x
    simp [b,l,LinearMap.comp_assoc]
  mp := by
    apply toLin'.injective
    simp only [toLin'_mul,toLin'_toMatrix',map_zero]
    apply LinearMap.ext
    intro x
    simp [p,m,LinearMap.comp_assoc]
  mq := by
    apply toLin'.injective
    simp only [toLin'_mul,toLin'_toMatrix',toLin'_one]
    apply LinearMap.ext
    intro x
    simp [q,m,LinearMap.comp_assoc]
  mb := by
    apply toLin'.injective
    simp only [toLin'_mul,toLin'_toMatrix',map_zero]
    apply LinearMap.ext
    intro x
    simp [b,m,LinearMap.comp_assoc]
  dp := by
    apply toLin'.injective
    simp only [toLin'_mul,toLin'_toMatrix',map_zero]
    apply LinearMap.ext
    intro x
    simp [p,d,LinearMap.comp_assoc]
  dq := by
    apply toLin'.injective
    simp only [toLin'_mul,toLin'_toMatrix',map_zero]
    apply LinearMap.ext
    intro x
    simp [q,d,LinearMap.comp_assoc]
  db := by
    apply toLin'.injective
    simp only [toLin'_mul,toLin'_toMatrix',toLin'_one]
    apply LinearMap.ext
    intro x
    simp [b,d,LinearMap.comp_assoc]

lemma chart_b {B : Matrix N I K} (hb : ∀ y, e (toLin' B y) = (0,y)) :
    (chart e).b = B := by
  apply toLin'.injective
  simp only [chart,toLin'_toMatrix']
  apply LinearMap.ext
  intro x
  exact e.injective (by rw [hb]; simp [b])

lemma visible {Z : Matrix N I K} (hz : ∀ y, (e (toLin' Z y)).2 = 0) :
    ∃ U V : Matrix I I K, Z = (chart e).p * U + (chart e).q * V := by
  refine ⟨toMatrix' (l e ∘ₗ toLin' Z),toMatrix' (m e ∘ₗ toLin' Z),?_⟩
  apply toLin'.injective
  simp only [chart,map_add,toLin'_mul,toLin'_toMatrix']
  apply LinearMap.ext
  intro x
  apply e.injective
  specialize hz x
  simp only [toLin'_apply] at hz
  simp [p,q,l,m]
  exact Prod.ext rfl hz

end Basis
end Frames3

end
end RateCut
