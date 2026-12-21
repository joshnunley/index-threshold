import Mathlib

/-! Simultaneous repair of small intersections after quotienting the
anchor span. Width and deficit here are actual dimensions, not limits. -/

namespace Threshold.Repair
noncomputable section
open Module Submodule Finset
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

lemma trim (U : Submodule K V) {w : ℕ} (h : w ≤ finrank K U) :
    ∃ W ≤ U, finrank K W = w := by
  let f : (Fin w → K) →ₗ[K] (Fin (finrank K U) → K) :=
    { toFun := fun x j => if hj : j.val < w then x ⟨j.val,hj⟩ else 0
      map_add' := by
        intro x y
        ext j
        simp only [Pi.add_apply]
        split <;> simp
      map_smul' := by
        intro a x
        ext j
        simp only [Pi.smul_apply,RingHom.id_apply]
        split <;> simp }
  have inj : Function.Injective f := by
    intro x y eq
    funext i
    have z := congrFun eq (Fin.castLE h i)
    simpa [f,i.isLt] using z
  let iso := LinearEquiv.ofFinrankEq (R := K) (Fin (finrank K U) → K) U
    (by simp)
  let g := iso.toLinearMap.comp f
  refine ⟨g.range.map U.subtype,U.map_subtype_le _,?_⟩
  rw [Submodule.finrank_map_subtype_eq,
    LinearMap.finrank_range_of_inj (show Function.Injective g from iso.injective.comp inj)]
  simp

lemma sup_width {J : Type*} (s : Finset J) (X : J → Submodule K V) :
    finrank K ↥(s.sup X) ≤ ∑ j ∈ s, finrank K (X j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj,Finset.sup_insert]
    have h := Submodule.finrank_sup_add_finrank_inf_eq (X j) (s.sup X)
    omega

theorem cut {J : Type*} (U : Submodule K V) (s : Finset J) (X : J → Submodule K V)
    {w : ℕ} (budget : w + ∑ j ∈ s, finrank K ↥(U ⊓ X j : Submodule K V) ≤ finrank K U) :
    ∃ W ≤ U, finrank K W = w ∧ ∀ j ∈ s, Disjoint W (X j) := by
  let B := s.sup (fun j => U ⊓ X j)
  have cost : finrank K B ≤ ∑ j ∈ s, finrank K ↥(U ⊓ X j : Submodule K V) :=
    sup_width s (fun j => U ⊓ X j)
  obtain ⟨C,comp⟩ := B.exists_isCompl
  have h := B.finrank_sup_add_finrank_inf_eq C
  rw [comp.sup_eq_top,comp.inf_eq_bot,finrank_top,finrank_bot] at h
  have bound := U.finrank_sup_add_finrank_inf_eq C
  have total := (U ⊔ C : Submodule K V).finrank_le
  obtain ⟨W,wc,wid⟩ := trim (U ⊓ C) (w := w) (by omega)
  refine ⟨W,wc.trans inf_le_left,wid,?_⟩
  intro j hj
  apply Submodule.disjoint_def.mpr
  intro v hv hX
  have bad : U ⊓ X j ≤ B := Finset.le_sup (f := fun j => U ⊓ X j) hj
  exact Submodule.disjoint_def.mp comp.disjoint v (bad ⟨(wc hv).1,hX⟩) (wc hv).2

end
end Threshold.Repair
