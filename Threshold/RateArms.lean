import Threshold.RateJoinRank

/-! Two overlapping coordinate lists with prescribed intersection and union bounds. -/

namespace RateCut
open Finset Function
open scoped Classical
noncomputable section

namespace Fraction
variable {a b c d x y z n : ℕ} {V W : Type} {r : ℝ}

variable [Finite W]

lemma split (S : Set W) (h : x+y ≤ S.ncard) :
    ∃ X Y : Set W, X ⊆ S ∧ Y ⊆ S ∧ Disjoint X Y ∧ X.ncard = x ∧ Y.ncard = y := by
  obtain ⟨X,hx,hc⟩ := Set.exists_subset_card_eq (show x ≤ S.ncard by omega)
  obtain ⟨Y,hy,hd⟩ := Set.exists_subset_card_eq
    (show y ≤ (S \ X).ncard by rw [Set.ncard_sdiff hx,hc]; omega)
  exact ⟨X,Y,hx,fun _ h => (hy h).1,Set.disjoint_right.mpr (fun _ h => (hy h).2),hc,hd⟩

lemma arm {T S X E : Set W} (ht : T ⊆ S) (hs : S.ncard = b+c) (hx : X ⊆ S)
    (he : E ⊆ Sᶜ) (hxc : X.ncard = x) (hec : E.ncard = x-c) (hc : c ≤ x) :
    ((S \ X) ∪ E).ncard = b ∧ (T ∪ ((S \ X) ∪ E)).ncard ≤ b+x := by
  have hl := Set.ncard_le_ncard hx
  have hd : Disjoint (S \ X) E := Set.disjoint_right.mpr (fun _ h hh => he h hh.1)
  constructor
  · rw [Set.ncard_union_eq hd,Set.ncard_sdiff hx,hec]
    omega
  apply (Set.ncard_le_ncard (show T ∪ ((S \ X) ∪ E) ⊆ S ∪ E by grind)).trans
  apply (Set.ncard_union_le ..).trans
  omega

lemma arms (e : x+y+z = b+c) (hc : c ≤ x) (hd : c ≤ y)
    (hW : 2*b ≤ Nat.card W) (T : Set W) (ht : T.ncard ≤ b+c) :
    ∃ L R : Set W, L.ncard = b ∧ R.ncard = b ∧
        (T ∪ L).ncard ≤ b+x ∧ (T ∪ R).ncard ≤ b+y ∧ (L ∩ R).ncard = z := by
  have hb : b+c ≤ Nat.card W := by omega
  obtain ⟨S,hs,_,hsc⟩ := Set.exists_subsuperset_card_eq (Set.subset_univ T) ht
    (by rwa [Set.ncard_univ])
  obtain ⟨X,Y,hx,hy,hxy,hxc,hyc⟩ := split S (show x+y ≤ S.ncard by omega)
  obtain ⟨E,F,he,hf,hef,hec,hfc⟩ := split Sᶜ
    (show x-c+(y-c) ≤ Sᶜ.ncard by rw [Set.ncard_compl]; omega)
  obtain ⟨hl,hl'⟩ := arm hs hsc hx he hxc hec hc
  obtain ⟨hr,hr'⟩ := arm hs hsc hy hf hyc hfc hd
  refine ⟨_,_,hl,hr,hl',hr',?_⟩
  have hj : ((S \ X) ∪ E) ∩ ((S \ Y) ∪ F) = S \ (X ∪ Y) := by
    rw [Set.disjoint_left] at hef
    grind
  rw [hj,Set.ncard_sdiff (Set.union_subset hx hy),Set.ncard_union_eq hxy]
  omega

end Fraction

end
end RateCut
