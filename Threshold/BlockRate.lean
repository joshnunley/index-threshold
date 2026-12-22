import Threshold.BlockKernel
import Threshold.RateMask

/-! Groupcast rates from actual finite-dimensional encoders. -/
namespace RateCut.Block
open Module Function
open scoped Classical
noncomputable section

def Rate {I : Type} (G : Game I) (K : Type) [Field K] (r : ℝ) :=
  ∀ ε : ℝ, 0 < ε →
    ∃ (X Y : Type) (_ : AddCommGroup X) (_ : Module K X) (_ : FiniteDimensional K X)
      (_ : AddCommGroup Y) (_ : Module K Y) (_ : FiniteDimensional K Y)
      (F : (I → X) →ₗ[K] Y),
      0 < finrank K X ∧ Valid G F ∧
        (finrank K Y : ℝ) ≤ (r+ε) * finrank K X

variable {K I X Y : Type} [Field K] [AddCommGroup X] [Module K X]
    [AddCommGroup Y] [Module K Y] {G : Game I}

def piece (i : I) (F : (I → X) →ₗ[K] Y) : X →ₗ[K] Y :=
  F.comp (LinearMap.single K (fun _ : I => X) i)

lemma piece_apply (i : I) (F : (I → X) →ₗ[K] Y) (x : X) :
    piece i F x = F (Pi.single i x) := rfl

lemma piece_inj (proper : Proper G) {F : (I → X) →ₗ[K] Y} (valid : Valid G F) (i : I) :
    Injective (piece i F) := by
  obtain ⟨J,hi,hg⟩ := proper i
  intro x y hxy
  rw [piece_apply,piece_apply] at hxy
  have h := validAt valid hi hg hxy (by
    intro j hj
    have hn : j ≠ i := fun e => hj (.inl e)
    simp [hn])
  simpa using h

/-- Every request of a valid linear encoder has a linear block decoder.
    Restrict the input variations to the demand and its unknown neighbors. -/
theorem decoder {F : (I → X) →ₗ[K] Y} (valid : Valid G F)
    {i : I} {J : Set I} (hi : i ∉ J) (hg : G i J) :
    ∃ D : Y →ₗ[K] X, D.comp (piece i F) = LinearMap.id ∧
      ∀ j ∈ J, D.comp (piece j F) = 0 := by
  let R : (I → X) →ₗ[K] (I → X) :=
    { toFun := fun x j => if j ∈ insert i J then x j else 0
      map_add' := by
        intro x y; funext j
        by_cases h : j ∈ insert i J <;> simp only [Pi.add_apply,h,ite_true,ite_false,zero_add]
      map_smul' := by
        intro c x; funext j
        by_cases h : j ∈ insert i J <;> simp only [Pi.smul_apply,RingHom.id_apply,h,ite_true,ite_false,smul_zero] }
  let C : (I → X) →ₗ[K] X := LinearMap.proj i
  obtain ⟨D,hD⟩ := factor (F.comp R) C (by
    intro x hx
    have hx' : F (R x) = F 0 := hx.trans (map_zero F).symm
    have h := validAt valid hi hg hx' (fun j hj => by simp only [R,LinearMap.coe_mk,AddHom.coe_mk,ite_eq_right hj,Pi.zero_apply])
    simpa [C,R] using h)
  have read (j : I) (hj : j ∈ insert i J) (x : X) :
      D (piece j F x) = (Pi.single j x : I → X) i := by
    have he : R (Pi.single j x) = Pi.single j x := by
      funext t
      by_cases ht : t = j
      · subst t; simp only [R,LinearMap.coe_mk,AddHom.coe_mk,ite_eq_left hj]
      simp [R,ht]
    have h := hD (Pi.single j x)
    rw [LinearMap.comp_apply,he] at h
    exact h
  refine ⟨D,?_,?_⟩
  · apply LinearMap.ext
    intro x
    simpa using read i (.inl rfl) x
  intro j hj
  have hne : i ≠ j := by rintro rfl; contradiction
  apply LinearMap.ext
  intro x
  simpa [hne] using read j (.inr hj) x

end
end RateCut.Block
