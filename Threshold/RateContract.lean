import Threshold.RateRank

/-! An operational lifting of a contracted rank certificate to storage at the old threshold. -/

namespace RateCut
open Finset Function
open scoped Classical
noncomputable section

variable {I D : Type} {G : Game I} {P : Game D} {r k e : ℝ}

/-- A certificate that scaling down by e and discarding the auxiliary
positions retains each requested increment. -/
structure Payload (G : Game I) (k e : ℝ) (ι : I → D) (T : Set D)
    (b : Box D r) : Prop where
  total : b.g (T ∪ Set.range ι) ≤ b.g T + e*k
  inc : ∀ i J, i ∉ J → G i J →
    b.g (insert (ι i) (T ∪ ι '' J)) ≥ b.g (T ∪ ι '' J) + e

lemma missing_image {ι : I → D} (inj : Injective ι) (T : Set D)
    (dis : Disjoint T (Set.range ι)) (J : Set I) :
    (T ∪ Set.range ι)ᶜ ∪ ι '' Jᶜ = (T ∪ ι '' J)ᶜ := by
  ext x
  simp only [Set.mem_union,Set.mem_compl_iff,Set.mem_range,Set.mem_image]
  rw [Set.disjoint_left] at dis
  simp only [Set.mem_range] at dis
  grind [Function.Injective]

variable [Fintype I] [Fintype D]

theorem Limit.contract (L : Limit P r) {ι : I → D} (inj : Injective ι)
    {T : Set D} (dis : Disjoint T (Set.range ι))
    (hk : 0 ≤ k) (he : 0 < e) (he' : e ≤ 1)
    (w : Payload G k e ι T L.box) : Possible G k := by
  apply L.restrict ι (T ∪ Set.range ι)ᶜ hk he he'
  · have h := w.total
    change L.rank _ ≤ L.rank _ + _ at h
    have hk0 : (T ∪ Set.range ι)ᶜ ∪ Set.range ι = Tᶜ := by
      rw [Set.disjoint_left] at dis
      ext x
      simp only [Set.mem_union,Set.mem_compl_iff]
      grind
    rw [hk0]
    unfold rank at h
    rw [Set.ncard_union_eq dis,Set.ncard_range_of_injective inj,Nat.card_eq_fintype_card,
      Nat.cast_add] at h
    linarith
  intro i J hi hg
  dsimp only
  rw [missing_image inj T dis]
  have hn : ι i ∉ T ∪ ι '' J := by
    rw [Set.disjoint_left] at dis
    rintro (hit|⟨a,ha,heq⟩)
    · exact dis hit ⟨i,rfl⟩
    exact hi (inj heq ▸ ha)
  rw [Set.image_insert_eq,show T ∪ insert (ι i) (ι '' J) =
        insert (ι i) (T ∪ ι '' J) by grind]
  rw [show (insert (ι i) (T ∪ ι '' J))ᶜ ∪ {ι i} = (T ∪ ι '' J)ᶜ by grind]
  have h := w.inc i J hi hg
  change L.rank _ ≥ L.rank _ + _ at h
  unfold rank at h
  rw [Set.ncard_insert_of_notMem hn,Nat.cast_add,Nat.cast_one] at h
  linarith

theorem contract {ι : I → D} (inj : Injective ι)
    {T : Set D} (dis : Disjoint T (Set.range ι))
    (hk : 0 ≤ k) (he : 0 < e) (he' : e ≤ 1)
    (w : ∀ b : Box D r, b.Meets P → Payload G k e ι T b) :
    Possible P r → Possible G k := by
  intro h
  obtain ⟨L⟩ := h.limit
  exact L.contract inj dis hk he he' (w L.box L.meets)

end
end RateCut
