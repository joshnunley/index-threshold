import Threshold.RateMirror

/-! Exact vertex and incidence counts. Incidences count ordered missing
pairs, so for a symmetric graph every edge contributes twice. -/
namespace RateCut
open Finset Function
open scoped Classical
noncomputable section

def arcs (G : Graph) := ∑ i, (G.miss i).ncard

namespace Mirror
open Label

lemma count_set {I : Type} [Fintype I] (p : I → Prop) :
    {i | p i}.ncard = ∑ i, if p i then 1 else 0 := by
  rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card,Fintype.card_subtype,Finset.sum_boole]
  simp

lemma sum_flip {I J : Type} [Fintype I] [Fintype J] (p : I → J → Prop) :
    ∑ i, {j | p i j}.ncard = ∑ j, {i | p i j}.ncard := by
  simp only [count_set]
  rw [Finset.sum_comm]

lemma cross_count (G : Graph) :
    (∑ i, (miss G (old i)).ncard) = ∑ p : G.D × Label, (hidden G p.1 p.2).ncard := by
  let rel := fun i (p : G.D × Label) => i ∈ hidden G p.1 p.2
  rw [← show (∑ p, {i | rel i p}.ncard) = ∑ p : G.D × Label, (hidden G p.1 p.2).ncard from rfl,
    ← sum_flip rel]
  apply sum_congr rfl
  intro i _
  have h : miss G (old i) = Sum.inr '' {p | rel i p} := by
    ext a
    simp [miss,old,pt,rel,eq_comm,and_comm]
  rw [h,Set.ncard_image_of_injective _ Sum.inr_injective]

lemma private_count (G : Graph) (i : G.D) (l : Label) :
    (miss G (pt i l)).ncard = (adj l).ncard + (hidden G i l).ncard := by
  have hd : Disjoint (pt i '' adj l) (old '' hidden G i l) := by
    rw [Set.disjoint_left]
    rintro _ ⟨j,_,rfl⟩ ⟨k,_,h⟩
    cases h
  have hi : Injective (pt i) := by intro x y h; simpa [pt] using h
  change (_ ∪ _ : Set (Place G.D)).ncard = _
  rw [Set.ncard_union_eq hd,Set.ncard_image_of_injective _ hi,
      Set.ncard_image_of_injective _ (show Injective old from Sum.inl_injective)]

lemma labels : (univ : Finset Label) =
    {u,v,c,x false,x true,o false,o true,y false,y true,z false,z true} := by
  ext a
  cases a <;> (try rename_i b; cases b) <;> simp

lemma label_card : Fintype.card Label = 11 := by decide

lemma adj_sum : ∑ l, (adj l).ncard = 34 := by
  rw [labels]
  simp [adj,Set.ncard_insert_of_notMem]

lemma cross_sum (G : Graph) (i : G.D) :
    (∑ l, (hidden G i l).ncard) = (G.miss i).ncard + 2 := by
  rw [labels]
  simp [hidden]

lemma vertices (G : Graph) : Fintype.card (graph G).D = 12 * Fintype.card G.D := by
  change Fintype.card (Place G.D) = _
  rw [Fintype.card_sum,Fintype.card_prod,label_card]
  ring

theorem incidences (G : Graph) :
    arcs (graph G) = 38 * Fintype.card G.D + 2 * arcs G := by
  change ∑ i, (miss G i).ncard = _
  rw [Fintype.sum_sum_type]
  change (∑ i, (miss G (old i)).ncard) + (∑ p : G.D × Label,
    (miss G (pt p.1 p.2)).ncard) = _
  rw [cross_count,Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp only [private_count,sum_add_distrib,adj_sum,cross_sum,sum_const,
    card_univ,smul_eq_mul,arcs]
  ring

end Mirror
end
end RateCut
