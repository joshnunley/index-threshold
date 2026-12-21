import Threshold.Repair
import Threshold.RateCover

/-! Exact, simultaneous decoding after deleting the finitely many bad
intersections in the quotient. The output is an actual linear encoder. -/

namespace Threshold.Repair
open RateCut Module Submodule Finset
open scoped Classical
noncomputable section
variable {I : Type} [Fintype I] {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {G : Game I} {w : ℕ}

def emit (f : I → (Fin w → K) →ₗ[K] V) : (I → Fin w → K) →ₗ[K] V where
  toFun x := ∑ i, f i (x i)
  map_add' := by intro x y; simp [Finset.sum_add_distrib]
  map_smul' := by intro a x; simp [Finset.smul_sum]

lemma decode {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (U : I → Submodule K V) (f : I → (Fin w → K) →ₗ[K] V)
    (inj : ∀ i, Function.Injective (f i)) (small : ∀ i x, f i x ∈ U i)
    (good : ∀ i J, i ∉ J → G i J → Disjoint (LinearMap.range (f i)) (J.toFinset.sup U)) :
    Valid G (emit f) := by
  intro i J hi hg x y eq known
  rw [look_eq] at known
  let z := x-y
  have zero : ∑ j, f j (z j) = 0 := by
    change emit f (x-y) = 0
    rw [map_sub,eq,sub_self]
  let P := J.toFinset.sup U
  have rem : ∑ j ∈ Finset.univ.erase i, f j (z j) ∈ P := by
    apply Submodule.sum_mem
    intro j hj
    by_cases h : j ∈ J
    · have l : U j ≤ P := Finset.le_sup (s := J.toFinset) (f := U) (by simpa)
      exact l (small j _)
    · have d : j ≠ i := (Finset.mem_erase.mp hj).1
      have e := known j (by simp [d,h])
      simp [z,e]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at zero
  have both : f i (z i) ∈ P := by
    rw [eq_neg_of_add_eq_zero_left zero]
    exact P.neg_mem rem
  have v := Submodule.disjoint_def.mp (good i J hi hg) _ ⟨z i,rfl⟩ both
  have h : z i = 0 := inj i (v.trans (map_zero _).symm)
  exact sub_eq_zero.mp h

def requests (G : Game I) (i : I) : Finset (Set I) :=
  Finset.univ.filter fun J => i ∉ J ∧ G i J

theorem encoder {K V : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (U : I → Submodule K V)
    (budget : ∀ i, w + ∑ J ∈ requests G i,
      finrank K ↥(U i ⊓ J.toFinset.sup U : Submodule K V) ≤ finrank K (U i)) :
    ∃ F : (I → Fin w → K) →ₗ[K] V, Valid G F := by
  choose W small dim dis using fun i =>
    cut (U i) (requests G i) (fun J => J.toFinset.sup U) (budget i)
  let iso (i) := LinearEquiv.ofFinrankEq (R := K) (Fin w → K) (W i) (by simp [dim i])
  let f (i) := (W i).subtype.comp (iso i).toLinearMap
  refine ⟨emit f,decode U f (fun i => (W i).subtype_injective.comp (iso i).injective)
    (fun i x => small i (iso i x).property) ?_⟩
  intro i J hi hg
  have h : J ∈ requests G i := by simp [requests,hi,hg]
  apply (dis i J h).mono_left
  rintro _ ⟨x,rfl⟩
  exact (iso i x).property

end
end Threshold.Repair
