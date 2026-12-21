import Threshold.RateTrim
import Threshold.RateLimit

/-! Finite counting in place of a tight-part theorem for almost-entropic vectors. -/

namespace RateCut
open Finset Function
open scoped Classical
noncomputable section

lemma part_ne {I D Q : Type} (ι : I → D) (K : Set D)
    {s : Finset (D → Q)} {x : D → Q} (hx : x ∈ s) :
    (part ι s K x).Nonempty :=
    ⟨x ∘ ι,mem_image_of_mem _ (cell_iff.mpr ⟨hx,rfl⟩)⟩

variable {I D : Type} [Fintype I] [Fintype D] {G : Game I} {G' : Game D}
  {r k e : ℝ}

/-- Fix an arbitrary list K in a storage profile. Suppose that keeping
one representative per old message leaves enough volume, and the
conditional list for each old request has exponent at most 1-e.
Then the old instance admits storage at rate k. -/
theorem Limit.restrict (L : Limit G' r) (ι : I → D) (K : Set D) (hk : 0 ≤ k)
    (he : 0 < e) (he' : e ≤ 1)
    (big : (Fintype.card I:ℝ) - e*k ≤ L.h (K ∪ Set.range ι) - L.h K)
    (small : ∀ i J, i ∉ J → G i J →
      let A := K ∪ ι '' (insert i J)ᶜ
      L.h (A ∪ {ι i}) - L.h A ≤ 1-e) :
    Possible G k := by
  intro ε hε
  obtain ⟨δ,hδ,hd,hb⟩ := ratio_tol (by positivity : (0:ℝ) ≤ Fintype.card I) hk he hε
  obtain ⟨m,hm,s,hr,hs⟩ := L.tight δ hδ (2 * Fintype.card (Set I))
  have hm' : 0 < m := by omega
  obtain ⟨x,hx,hf⟩ := H_fiber s.ne K (Set.range ι)
  have hp : (part ι s.words K x).Nonempty := part_ne _ _ hx
  have hq : Fintype.card (Fin m → s.Q) = Fintype.card s.Q ^ m := by
    rw [Fintype.card_fun,Fintype.card_fin]
  refine trim hk he he' hε hd hb s.big hm' hr hq (hm.trans s.many).le _ hp ?_ ?_
  · have hv := part_log ι K hx
    rw [← hq]
    linarith only [big,hv,hf,(hs K).2,(hs (K ∪ Set.range ι)).1]
  intro w hw i J hi hg
  let A := K ∪ ι '' (insert i J)ᶜ
  have hQ := Nat.lt_trans Nat.one_pos s.big
  obtain ⟨ho,hlist⟩ := part_list ι K (x:=x) (pow_pos hQ 3) s.ne s.reg i J w hw
  have hlim : L.h (A ∪ {ι i}) - L.h A ≤ 1-e := small i J hi hg
  refine ⟨ho,?_⟩
  rw [hq,vol_scale_pow s.big hm'] at hlist
  norm_num only [Nat.cast_ofNat] at hlist
  have h1 := (hs A).1
  have h2 := (hs (A ∪ {ι i})).2
  unfold A at h1 h2 hlim
  linarith only [hlim,hlist,h1,h2,hr]

end
end RateCut
