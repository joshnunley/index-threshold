import Threshold.RateEnds

/-! The anchors can be separated in two steps, within any one frame. -/

namespace RateCut
open Finset Function
open scoped Classical
noncomputable section

namespace Fraction
variable {a b c d x y z n : ℕ} {V W : Type} {r : ℝ}

namespace Site
variable {G : Graph} {F : Frames G a}

structure Roof (F : Frames G a) (n : ℕ) where
  root : G.D
  mark : Fin 3 → Set (Axis G.D n)
  start : mark 0 = pair n 0
  finish : Disjoint (pair n (n-1)) (mark (Fin.last 2))
  width : ∀ i, (mark i).ncard = n+1
  loc : ∀ i, Within (mark i) (F.space root)
  bound : ∀ i : Fin 2, (mark i.castSucc ∪ mark i.succ).ncard ≤ n+1+1

lemma roof (F : Frames G a) (hn : 0 < n) (h : Nonempty G.D) :
    Nonempty (Roof F n) := by
  obtain ⟨i⟩ := h
  let S := pool n (F.space i)
  let g : ↥S → Axis G.D n := Subtype.val
  have hi : Injective g := Subtype.val_injective
  have hs : 2*(n+1) ≤ Nat.card ↥S := by
    change _ ≤ (pool n (F.space i)).ncard
    rw [pool_card,F.card]
    omega
  have hu (j) : pair n j ⊆ Set.range g :=
    fun w hw => ⟨⟨w,pool_iff.mpr (pair_within _ _ _) hw⟩,rfl⟩
  have hw (j) (hj : j < n) : (g ⁻¹' pair n j).ncard = n+1 := by
    rw [Set.ncard_preimage_of_injective_subset_range hi (hu j),pair_card hj]
  have he : ((g ⁻¹' pair n 0) ∩ (g ⁻¹' pair n (n-1))).ncard = 2*1 := by
    rw [← Set.preimage_inter,Set.ncard_preimage_of_injective_subset_range hi
      (Set.inter_subset_left.trans (hu 0)),contact _ hn]
  obtain ⟨v,hv,hf,hk,hb⟩ := path (n:=2) (z:=1) hs (hw _ hn) (hw (n-1) (by omega)) he
  refine ⟨i,(fun j => g '' v j),?_,?_,?_,?_,?_⟩
  · rw [hv,Set.image_preimage_eq_iff.mpr (hu _)]
  · rw [Set.disjoint_right]
    rintro _ ⟨p,hp,rfl⟩ hq
    exact Set.disjoint_left.mp hf hp hq
  · intro j
    rw [Set.ncard_image_of_injective _ hi,hk]
  · intro j
    apply pool_iff.mp
    rintro _ ⟨p,_,rfl⟩
    exact p.property
  intro j
  rw [← Set.image_union,Set.ncard_image_of_injective _ hi]
  exact hb j

end Site
end Fraction

end
end RateCut
