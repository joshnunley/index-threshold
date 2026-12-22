import Mathlib

/-! Two finite-dimensional facts for the operational linear transfer.
    No common basis or decoder is supplied as an input. -/
namespace RateCut.Block
open Module Function
noncomputable section

variable {K X Y Z : Type} [Field K]
  [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
  [AddCommGroup Z] [Module K Z]

lemma factor (A : X →ₗ[K] Y) (C : X →ₗ[K] Z)
    (h : ∀ x, A x = 0 → C x = 0) : ∃ B : Y →ₗ[K] Z, ∀ x, B (A x) = C x := by
  obtain ⟨S,hS⟩ := A.rangeRestrict.exists_rightInverse_of_surjective A.range_rangeRestrict
  obtain ⟨B,hB⟩ := (C.comp S).exists_extend
  refine ⟨B,fun x => ?_⟩
  have hs : A (S (A.rangeRestrict x)) = A x :=
    congrArg Subtype.val (LinearMap.congr_fun hS (A.rangeRestrict x))
  have hb : B (A x) = C (S (A.rangeRestrict x)) :=
    LinearMap.congr_fun hB (A.rangeRestrict x)
  rw [hb,← sub_eq_zero,← map_sub]
  exact h _ (by rw [map_sub,hs,sub_self])

lemma inclusion {m n : ℕ} (h : m ≤ n) :
    ∃ F : (Fin m → K) →ₗ[K] (Fin n → K), Injective F := by
  let F : (Fin m → K) →ₗ[K] (Fin n → K) :=
    { toFun := fun x i => if hi : i.val < m then x ⟨i.val,hi⟩ else 0
      map_add' := by intro x y; funext i; by_cases hi : i.val < m <;> simp [hi]
      map_smul' := by intro a x; funext i; by_cases hi : i.val < m <;> simp [hi] }
  refine ⟨F,fun x y e => funext fun i => ?_⟩
  simpa [F,i.isLt] using congrFun e (Fin.castLE h i)

lemma embed [FiniteDimensional K X] [FiniteDimensional K Y]
    (h : finrank K X ≤ finrank K Y) : ∃ F : X →ₗ[K] Y, Injective F := by
  obtain ⟨F,hF⟩ := inclusion (K:=K) h
  let i := (Module.finBasis K X).equivFun
  let j := (Module.finBasis K Y).equivFun.symm
  exact ⟨j.toLinearMap.comp (F.comp i.toLinearMap), j.injective.comp (hF.comp i.injective)⟩

lemma avoid [FiniteDimensional K X] [FiniteDimensional K Y] [FiniteDimensional K Z]
    (A : X →ₗ[K] Y) (hA : Injective A)
    (h : finrank K X + finrank K Z ≤ finrank K Y) :
    ∃ F : Z →ₗ[K] Y, ∀ z x, F z = A x → z = 0 := by
  obtain ⟨D,hD⟩ := A.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hA)
  have hs : Surjective D := fun x => ⟨A x,LinearMap.congr_fun hD x⟩
  have hdim : finrank K X + finrank K (LinearMap.ker D) = finrank K Y := by
    have ht := D.finrank_range_add_finrank_ker
    rwa [LinearMap.range_eq_top.mpr hs,finrank_top] at ht
  obtain ⟨F,hF⟩ := embed (K:=K) (X:=Z) (Y:=LinearMap.ker D) (by omega)
  refine ⟨D.ker.subtype.comp F,fun z x he => ?_⟩
  have hx : x = 0 := calc
    x = D (A x) := (LinearMap.congr_fun hD x).symm
    _ = 0 := by rw [← he]; exact (F z).property
  rw [hx,map_zero] at he
  exact hF (by rw [map_zero]; exact Subtype.ext he)

end
end RateCut.Block
