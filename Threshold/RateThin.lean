import Mathlib

/-! Choosing a subalphabet to avoid short lists of forbidden alternatives. -/

namespace RateCut
open Finset Function
open scoped Classical
noncomputable section

variable {Y Z : Type} [Fintype Y] [Fintype Z]

def hit (x : Y × Z) : Finset (Y → Z) := univ.filter fun f => f x.1 = x.2

@[simp] lemma hit_iff {x : Y × Z} {f : Y → Z} : f ∈ hit x ↔ f x.1 = x.2 := by simp [hit]

lemma countHit (x : Y × Z) (S : Finset (Y → Z))
    (hv : ∀ f a, f ∈ S → update f x.1 a ∈ S) :
    Fintype.card Z * #(S ∩ hit x) = #S := by
  have hs : ∀ z : Z, #(S.filter fun f => f x.1 = z) = #(S ∩ hit x) := by
    intro z
    let u : (Y → Z) → (Y → Z) := fun f => update f x.1 (Equiv.swap z x.2 (f x.1))
    have inv : ∀ f, u (u f) = f := by
      intro f
      ext y
      by_cases hy : y = x.1
      · subst y; simp [u]
      simp [u, hy]
    apply Finset.card_bij' (fun f _ => u f) (fun f _ => u f) _ _
      (fun f _ => inv f) (fun f _ => inv f)
    · intro f hf
      obtain ⟨h,h'⟩ := mem_filter.mp hf
      exact mem_inter.mpr ⟨hv f _ h,hit_iff.mpr (by simp [u,h'])⟩
    · intro f hf
      obtain ⟨h,h'⟩ := mem_inter.mp hf
      exact mem_filter.mpr ⟨hv f _ h,by simp [u,hit_iff.mp h']⟩
  have t := Finset.sum_card_fiberwise_eq_card_filter S univ (fun f => f x.1)
  simpa [hs] using t

lemma twoHit {x a : Y × Z} (ha : a ≠ x) :
    Fintype.card Z * #(hit x ∩ hit a) ≤ #(hit x) := by
  by_cases h : a.1 = x.1
  · have hd : hit x ∩ hit a = ∅ := by
      ext f
      simp only [mem_inter, hit_iff, h, notMem_empty, iff_false]
      intro he
      exact ha (Prod.ext h (he.2.symm.trans he.1))
    simp [hd]
  apply le_of_eq (countHit a (hit x) _)
  intro f z hf
  simp [Ne.symm h,hit_iff.mp hf]

def clean (x : Y × Z) (bad : Finset (Y × Z)) := hit x \ (bad.erase x).biUnion hit

lemma cleanMany (x : Y × Z) (bad : Finset (Y × Z))
    (h : 2 * #bad ≤ Fintype.card Z) :
    Fintype.card (Y → Z) ≤ 2 * Fintype.card Z * #(clean x bad) := by
  let L := (bad.erase x).biUnion fun a => hit x ∩ hit a
  have bound : Fintype.card Z * #L ≤ #bad * #(hit x) := by
    calc
      _ ≤ Fintype.card Z * ∑ a ∈ bad.erase x, #(hit x ∩ hit a) :=
        Nat.mul_le_mul_left _ Finset.card_biUnion_le
      _ = _ := Finset.mul_sum ..
      _ ≤ ∑ _a ∈ bad.erase x, #(hit x) := Finset.sum_le_sum (fun a ha =>
        twoHit (mem_erase.mp ha).1)
      _ ≤ _ := by simp only [sum_const,smul_eq_mul]; exact Nat.mul_le_mul_right _ card_erase_le
  have parts : #(hit x) ≤ #(clean x bad) + #L := by
    apply le_trans _ (card_union_le _ _)
    apply card_le_card
    intro f hf
    by_cases hh : f ∈ (bad.erase x).biUnion hit
    · obtain ⟨a,ha,hf'⟩ := mem_biUnion.mp hh
      exact mem_union.mpr (.inr (mem_biUnion.mpr ⟨a,ha,mem_inter.mpr ⟨hf,hf'⟩⟩))
    exact mem_union.mpr (.inl (mem_sdiff.mpr ⟨hf,hh⟩))
  have hc : Fintype.card Z * #(hit x) = Fintype.card (Y → Z) := by
    simpa using countHit x univ (by simp)
  rw [← hc]
  nlinarith [Nat.mul_le_mul_left (Fintype.card Z) parts,Nat.mul_le_mul_right (#(hit x)) h]

variable {Ω I : Type} [Nonempty Z]

lemma thinOne (s : Finset Ω) (val : Ω → Y × Z) (bad : Ω → Finset (Y × Z))
    (h : ∀ x ∈ s, 2 * #(bad x) ≤ Fintype.card Z) :
    ∃ t ⊆ s, #s ≤ 2 * Fintype.card Z * #t ∧
      ∀ x ∈ t, ∀ y ∈ t, ((val x).1 = (val y).1 ∨ val y ∈ bad x) → val x = val y := by
  let E (x : Ω) := clean (val x) (bad x)
  let F (f : Y → Z) := s.filter fun x => f ∈ E x
  let n := 2 * Fintype.card Z
  have ea : ∑ f, #(F f) = ∑ x ∈ s, #(E x) := by
    simp only [F, card_filter]
    rw [sum_comm]
    simp
  have he : ∃ f, #s ≤ n * #(F f) := by
    by_contra! hx
    have hl : ∑ f, n * #(F f) < ∑ _ : Y → Z, #s :=
      sum_lt_sum_of_nonempty univ_nonempty (fun i _ => hx i)
    rw [← mul_sum,ea,mul_sum] at hl
    apply (not_le.mpr hl)
    calc
      _ = ∑ _x ∈ s, Fintype.card (Y → Z) := by simp [mul_comm]
      _ ≤ _ := sum_le_sum fun x hx' => cleanMany _ _ (h x hx')
  obtain ⟨f,hf⟩ := he
  refine ⟨F f,filter_subset ..,hf,?_⟩
  intro x hx y hy he'
  obtain ⟨ex,hn⟩ := mem_sdiff.mp (mem_filter.mp hx).2
  have ey := (mem_sdiff.mp (mem_filter.mp hy).2).1
  rcases he' with hh | hb
  · exact Prod.ext hh ((hit_iff.mp ex).symm.trans ((congrArg f hh).trans (hit_iff.mp ey)))
  by_contra hne
  exact hn (mem_biUnion.mpr ⟨val y,mem_erase.mpr ⟨Ne.symm hne,hb⟩,ey⟩)

lemma thinAll (s : Finset Ω) (val : Ω → I → Y × Z) (bad : I → Ω → Finset (Y × Z))
    (h : ∀ i, ∀ x ∈ s, 2 * #(bad i x) ≤ Fintype.card Z) (J : Finset I) :
    ∃ t ⊆ s, #s ≤ (2 * Fintype.card Z) ^ #J * #t ∧
      ∀ i ∈ J, ∀ x ∈ t, ∀ y ∈ t, ((val x i).1 = (val y i).1 ∨ val y i ∈ bad i x) →
        val x i = val y i := by
  induction J using Finset.induction_on with
  | empty => exact ⟨s,Subset.rfl,by simp,by simp⟩
  | @insert i J hi ih =>
    obtain ⟨r,hrs,hr,hp⟩ := ih
    obtain ⟨t,htr,ht,he⟩ := thinOne r (fun x => val x i) (bad i) fun x hx => h i x (hrs hx)
    refine ⟨t,Subset.trans htr hrs, hr.trans ?_,?_⟩
    · rw [card_insert_of_notMem hi,pow_succ,mul_assoc]
      exact Nat.mul_le_mul_left _ ht
    intro j hj x hx y hy
    rcases mem_insert.mp hj with rfl | hj
    · exact he x hx y hy
    exact hp j hj x (htr hx) y (htr hy)

end
end RateCut
