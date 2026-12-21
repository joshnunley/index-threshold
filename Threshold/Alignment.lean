import Threshold.RateRules

/-! A finite test at two. Components may be encoded by subsets of the
message set. The condition permits the empty instance. -/
namespace Threshold
open RateCut
variable {I : Type} {G : Game I} {q : ℝ}

def Paint {K : Type} (G : Game I) (c : I → K) : Prop :=
  ∀ i J, i ∉ J → G i J →
    (∀ j ∈ J, ∀ k ∈ J, c j = c k) ∧ (∀ j ∈ J, c i ≠ c j)

def Aligned (G : Game I) := ∃ c : I → Set I, Paint G c

lemma same_rank (r : Box I q) {S T : Set I} (eq : r.g S = r.g T) (sub : S ⊆ T)
    (U : Set I) : r.g (S ∪ U) = r.g (T ∪ U) := by
  have l := r.marginal sub U
  exact le_antisymm (r.mono (Set.union_subset_union sub Set.Subset.rfl)) (by linarith)

theorem paint_of_rank (r : Box I 2) (full : Proper G) (h : r.Meets G) :
    Aligned G := by
  let label := fun i : I => {j : I | r.g ({i} ∪ {j}) = 1}
  refine ⟨label, ?_⟩
  intro i J hi hj
  have d := h i J hi hj
  have low := r.bound
  rw [← Set.singleton_union] at d
  have one (j : I) (hJ : j ∈ J) : r.g {j} = r.g J := by
    have z := r.mono (Set.singleton_subset_iff.mpr hJ)
    have t := r.mono (Set.subset_univ ({i} ∪ J))
    linarith only [z,t,d,low,h.one full j]
  constructor
  · intro j hj' k hk
    ext a
    change r.g ({j} ∪ {a}) = 1 ↔ r.g ({k} ∪ {a}) = 1
    rw [same_rank r (one j hj') (Set.singleton_subset_iff.mpr hj'),
        same_rank r (one k hk) (Set.singleton_subset_iff.mpr hk)]
  · intro j hj' eq
    have z : i ∈ label j := by
      rw [← eq]
      change r.g ({i} ∪ {i}) = 1
      rw [Set.union_self,h.one full]
    change r.g ({j} ∪ {i}) = 1 at z
    rw [same_rank r (one j hj') (Set.singleton_subset_iff.mpr hj'),
        Set.union_comm] at z
    linarith only [one j hj', h.one full j,d,z]

variable [Fintype I]

theorem paint_valid {K : Type} [Field K] {c : I → K} (a : Paint G c) :
    Valid G (fun x : I → K => (∑ i, x i, ∑ i, c i * x i)) := by
  classical
  intro i J hi hj x y eq known
  rw [look_eq] at known
  obtain ⟨eq₁,eq₂⟩ := Prod.mk.inj eq
  rcases J.eq_empty_or_nonempty with rfl|⟨j,hj'⟩
  · have d := Finset.sum_congr (s₂ := Finset.univ.erase i) rfl
      (show ∀ k ∈ Finset.univ.erase i, x k = y k from fun k hk =>
        known k (by simpa using (Finset.mem_erase.mp hk).1))
    rw [← Finset.add_sum_erase _ x (Finset.mem_univ i),
        ← Finset.add_sum_erase _ y (Finset.mem_univ i),d] at eq₁
    exact add_right_cancel eq₁
  have neg := (a i J hi hj).2 j hj'
  have collapse : (∑ k, (c k - c j) * (x k - y k)) =
      (c i-c j) * (x i-y i) := by
    refine Finset.sum_eq_single i ?_ (by simp)
    intro k _ hk
    by_cases hJ : k ∈ J
    · rw [(a i J hi hj).1 k hJ j hj',sub_self,zero_mul]
    · rw [known k (by simp [hk,hJ]),sub_self,mul_zero]
  have z : (∑ k, (c k - c j) * (x k - y k)) = 0 := by
    simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum, eq₁, eq₂,
      sub_self]
  rw [collapse] at z
  exact sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left (sub_ne_zero.mpr neg))

theorem aligned_iff (full : Proper G) : Broadcast G 2 ↔ Aligned G := by
  constructor
  · intro p
    obtain ⟨L⟩ := p.possible.limit
    exact paint_of_rank L.box full L.meets
  · rintro ⟨c,h⟩ ε hε
    classical
    obtain ⟨p,hp,prime⟩ := Nat.exists_infinite_primes (Fintype.card (Set I))
    let primeFact : Fact p.Prime := ⟨prime⟩
    obtain ⟨u⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card (Set I) ≤ Fintype.card (ZMod p) by rw [ZMod.card]; exact hp)
    have a : Paint G (u ∘ c) := by
      intro i J hi hj
      exact ⟨fun j hj' k hk => congrArg u ((h i J hi hj).1 j hj' k hk),
             fun j hj' eq => (h i J hi hj).2 j hj' (u.injective eq)⟩
    refine ⟨ZMod p,ZMod p × ZMod p,inferInstance,inferInstance,_,?_,paint_valid a,?_⟩
    · rw [ZMod.card]; exact prime.one_lt
    · rw [Fintype.card_prod,ZMod.card,vol_prod p prime.pos prime.pos,vol_self prime.one_lt]
      linarith

end Threshold
