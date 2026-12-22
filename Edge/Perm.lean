import Threshold.RankUniform

/-! Hamming disagreements bound rank loss over an arbitrary field.
    No characteristic assumption or finite-field counting is needed. -/
namespace RateCut.Source
open Module Equiv Function
open scoped Classical
noncomputable section

variable {I : Type} [Fintype I] {K : Type} [Field K] {σ τ : Perm I}

def act (K : Type) [Field K] (σ : Perm I) : (I → K) →ₗ[K] (I → K) where
  toFun x i := x (σ.symm i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma product (σ τ : Perm I) : act K (σ * τ) = (act K σ).comp (act K τ) := by
  ext x i
  rfl

def err (σ τ : Perm I) := Finset.univ.filter (fun i => σ i ≠ τ i)
def fixed (σ : Perm I) := Finset.univ.filter (fun i => σ i = i)
def short (σ : Perm I) (d : ℕ) :=
  (Finset.range d).biUnion fun j => fixed (σ^(j+1))

def restrict {J : Type} (A : Submodule K (I → K)) (p : J → I) :
    A →ₗ[K] (J → K) where
  toFun x i := x.val (p i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem disagreement (K : Type) [Field K] (σ τ : Perm I) :
    finrank K ↥(act K σ - act K τ).range ≤ (err σ τ).card := by
  let A := (act K σ - act K τ).range
  let F := restrict A (fun i : ↥(err σ τ) => σ i)
  have inj : Injective F := by
    rintro ⟨_,x,rfl⟩ ⟨_,y,rfl⟩ he
    apply Subtype.ext
    funext i
    by_cases hi : σ.symm i ∈ err σ τ
    · have h := congrFun he ⟨σ.symm i,hi⟩
      change ((act K σ - act K τ) x) (σ (σ.symm i)) =
        ((act K σ - act K τ) y) (σ (σ.symm i)) at h
      rwa [σ.apply_symm_apply] at h
    have h : σ.symm i = τ.symm i := by
      apply τ.injective
      simp only [err,Finset.mem_filter,Finset.mem_univ,true_and,not_not,σ.apply_symm_apply] at hi
      rw [τ.apply_symm_apply,← hi]
    change x (σ.symm i) - x (τ.symm i) = y (σ.symm i) - y (τ.symm i)
    rw [h,sub_self,sub_self]
  simpa only [finrank_pi,Fintype.card_coe] using F.finrank_le_finrank_of_injective inj

lemma longer {i : I} {d a b : ℕ} (good : i ∉ short σ d)
    (h : a ≤ d) (hab : b < a) (e : (σ^a) i = (σ^b) i) : False := by
  have h₁ : σ^a = σ^b * σ^(a-b) := by rw [← pow_add,show b+(a-b)=a by omega]
  rw [h₁,Perm.mul_apply] at e
  apply good
  refine Finset.mem_biUnion.mpr ⟨a-b-1,Finset.mem_range.mpr (by omega),?_⟩
  rw [show a-b-1+1=a-b by omega]
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _ ,(σ^b).injective e⟩

def fixedSpace (K : Type) [Field K] (σ : Perm I) :=
  (LinearMap.id - act K σ).ker

omit [Fintype I] in
lemma invariant (x : fixedSpace K σ) (i : I) (a : ℕ) :
    x.val ((σ^a) i) = x.val i := by
  induction a with
  | zero => rw [pow_zero,Perm.one_apply]
  | succ a ih =>
    rw [pow_succ',Perm.mul_apply]
    have h : ((LinearMap.id - act K σ) : (I → K) →ₗ[K] (I → K)) x.val = 0 := x.property
    have hi := congrFun h (σ ((σ^a) i))
    change x.val (σ ((σ^a) i)) - x.val (σ.symm (σ ((σ^a) i))) = 0 at hi
    rw [σ.symm_apply_apply,sub_eq_zero] at hi
    exact hi.trans ih

end
end RateCut.Source
