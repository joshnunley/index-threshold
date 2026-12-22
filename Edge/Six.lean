import Edge.Allowance

/-! Six main checks, one low-rank correction per square and one
    projection of the marked mask. The construction is a linear map. -/
namespace RateCut.Source
open Module Equiv Function
open scoped Classical
noncomputable section

abbrev Checks := Fin 4 ⊕ Bool

variable {D Q I : Type} [Fintype Q] [Fintype I] {K : Type} [Field K]
    {G : Game D} {ε : ℝ}

def Readable (G : Game D) (x : D → I → K) :=
  ∀ i J, i ∉ J → G i J → Apart (insert i J) x 0 → x i = 0

theorem six (σ : Perm I) (a b : Q → Perm I) (M : D) (tag : Q → (D → I → K) →ₗ[K] (I → K))
    (B : (D → I → K) →ₗ[K] (Checks → I → K))
    (h : ∀ x, B x = 0 → (∀ q, act K (a q) (tag q x) = act K (b q) (tag q x)) →
      (act K σ (x M) = x M → x M = 0) → Readable G x)
    (hi : 0 < Fintype.card I) (hl : (loss K σ a b:ℝ) ≤ ε*Fintype.card I) :
    Block.Rate G K (6+ε) := by
  let A := fixedSpace K σ
  obtain ⟨P,hp⟩ := Block.factor A.subtype (LinearMap.id : A →ₗ[K] A)
    (by intro z hz; exact A.subtype_injective (hz.trans (map_zero A.subtype).symm))
  let R (q : Q) := act K (a q) - act K (b q)
  let T := ((Checks → I → K) × (A × ((q : Q) → ↥(R q).range)))
  let H : (D → I → K) →ₗ[K] T :=
    B.prod ((P.comp (LinearMap.proj M)).prod (LinearMap.pi (fun q =>
      (R q).rangeRestrict.comp (tag q))))
  have zero (x) (hx : H x = 0) : Readable G x := by
    obtain ⟨hb,ht⟩ := Prod.mk.inj hx
    obtain ⟨hm,hr⟩ := Prod.mk.inj ht
    apply h x hb
    · intro q
      have heq : R q (tag q x) = 0 := congrArg Subtype.val (congrFun hr q)
      exact sub_eq_zero.mp heq
    intro he
    have ha : x M ∈ A := by
      change x M - act K σ (x M) = 0
      rw [he,sub_self]
    have hy := hp ⟨x M,ha⟩
    have hz : (⟨x M,ha⟩ : A) = 0 := hy.symm.trans hm
    exact congrArg Subtype.val hz
  intro δ hd
  refine ⟨I → K,T,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,H,by simpa,?_,?_⟩
  · intro i J h₁ h₂ x y he hk
    rw [look_eq] at hk
    apply sub_eq_zero.mp
    exact zero (x-y) (by rw [map_sub,he,sub_self]) _ _ h₁ h₂
      (fun j hj => by simp [hk j hj])
  have eq : finrank K T = 6*Fintype.card I + loss K σ a b := by
    unfold T
    rw [finrank_prod,finrank_prod,finrank_pi_fintype,finrank_pi_fintype,finrank_pi_fintype]
    simp only [finrank_self,Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one,Checks,
      Fintype.card_sum,Fintype.card_fin,Fintype.card_bool]
    rfl
  rw [eq,finrank_pi,Nat.cast_add,Nat.cast_mul]
  push_cast
  linarith [mul_nonneg hd.le (Nat.cast_nonneg (α:=ℝ) (Fintype.card I))]

end
end RateCut.Source
