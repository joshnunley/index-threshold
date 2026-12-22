import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic

/-! Three-colorings of finite sets in which marked vertices avoid the color zero. A connected set
    can be filled greedily as soon as one vertex has room, so an obstruction is a connected part in
    which every vertex is tight. -/

namespace RateCut.Cert.Subcubic
open scoped Classical

variable {V : Type} {X : SimpleGraph V} {S T C M : Finset V} {u v w x y : V}

/-- The neighbors inside a set. -/
noncomputable def near (X : SimpleGraph V) (S : Finset V) (u : V) : Finset V :=
  S.filter (X.Adj u)

theorem mem_near : v ∈ near X S u ↔ v ∈ S ∧ X.Adj u v := by simp [near]

theorem near_mono (h : T ⊆ S) : near X T u ⊆ near X S u := Finset.filter_subset_filter _ h

def Closed (X : SimpleGraph V) (S C : Finset V) : Prop :=
  C ⊆ S ∧ ∀ u ∈ C, ∀ w ∈ S, X.Adj u w → w ∈ C

/-- The connected part of a vertex. -/
noncomputable def part (X : SimpleGraph V) (S : Finset V) (x : V) : Finset V :=
  S.filter fun y => ∀ C, Closed X S C → x ∈ C → y ∈ C

theorem part_closed : Closed X S (part X S x) := by
  refine ⟨Finset.filter_subset _ _,fun u hu w hw h => ?_⟩
  simp only [part,Finset.mem_filter] at hu ⊢
  exact ⟨hw,fun C hC hx => hC.2 u (hu.2 C hC hx) w hw h⟩

theorem mem_part (hx : x ∈ S) : x ∈ part X S x := by
  simp only [part,Finset.mem_filter]
  exact ⟨hx,fun _ _ h => h⟩

theorem part_least (hC : Closed X S C) (hx : x ∈ C) : part X S x ⊆ C := by
  intro y hy
  simp only [part,Finset.mem_filter] at hy
  exact hy.2 C hC hx

theorem part_connected (hx : x ∈ S) (hC : Closed X (part X S x) C) (hn : C.Nonempty) :
    C = part X S x := by
  have hP := part_closed (X:=X) (S:=S) (x:=x)
  have hS : Closed X S C := ⟨hC.1.trans hP.1,fun u hu w hw h =>
    hC.2 u hu w (hP.2 u (hC.1 hu) w hw h) h⟩
  by_cases h : x ∈ C
  · exact hC.1.antisymm (part_least hS h)
  exfalso
  obtain ⟨y,hy⟩ := hn
  have hD : Closed X S (part X S x \ C) := by
    refine ⟨Finset.sdiff_subset.trans hP.1,fun u hu w hw h => ?_⟩
    rw [Finset.mem_sdiff] at hu ⊢
    exact ⟨hP.2 u hu.1 w hw h,fun hc => hu.2 (hC.2 w hc u hu.1 h.symm)⟩
  exact (Finset.mem_sdiff.mp (part_least hD (Finset.mem_sdiff.mpr ⟨mem_part hx,h⟩)
    (hC.1 hy))).2 hy

theorem part_eq (hx : x ∈ S) (hy : y ∈ part X S x) : part X S y = part X S x := by
  have hP := part_closed (X:=X) (S:=S) (x:=x)
  have hQ := part_closed (X:=X) (S:=S) (x:=y)
  have sub := part_least hP hy
  exact part_connected hx ⟨sub,fun u hu w hw h => hQ.2 u hu w (hP.1 hw) h⟩ ⟨y,mem_part (hP.1 hy)⟩

theorem near_closed (hC : Closed X S C) (hu : u ∈ C) : near X C u = near X S u := by
  ext w
  simp only [mem_near]
  exact ⟨fun h => ⟨hC.1 h.1,h.2⟩,fun h => ⟨hC.2 u hu w h.1 h.2,h.2⟩⟩

/-- A proper coloring inside S. -/
def Proper (X : SimpleGraph V) (S : Finset V) (c : V → Fin 3) : Prop :=
  ∀ u ∈ S, ∀ w ∈ S, X.Adj u w → c u ≠ c w

/-- A proper coloring that avoids zero at the marks. -/
def Good (X : SimpleGraph V) (S M : Finset V) : Prop :=
  ∃ c, Proper X S c ∧ ∀ u ∈ S, u ∈ M → c u ≠ 0

noncomputable def mark (M : Finset V) (u : V) : ℕ := if u ∈ M then 1 else 0

theorem mark_mem (h : u ∈ M) : mark M u = 1 := by simp [mark,h]
theorem mark_not (h : u ∉ M) : mark M u = 0 := by simp [mark,h]

theorem fill (n : ℕ) : ∀ S : Finset V, S.card = n →
    (∀ u ∈ S, (near X S u).card + mark M u ≤ 3) →
    (∀ C, Closed X S C → C.Nonempty → ∃ u ∈ C, (near X S u).card + mark M u < 3) →
    Good X S M := by
  induction n with
  | zero =>
    intro S h _ _
    rw [Finset.card_eq_zero] at h
    subst h
    exact ⟨fun _ => 0,by simp [Proper],by simp⟩
  | succ n ih =>
    intro S hS cap room
    have hn : S.Nonempty := by
      rw [← Finset.card_pos]
      omega
    obtain ⟨v,hv,hr⟩ := room S ⟨subset_rfl,fun _ _ w hw _ => hw⟩ hn
    have sub : S.erase v ⊆ S := Finset.erase_subset _ _
    obtain ⟨c,hc,hm⟩ := ih (S.erase v) (by rw [Finset.card_erase_of_mem hv,hS]; rfl)
      (fun u hu => (Nat.add_le_add_right (Finset.card_le_card (near_mono sub)) _).trans
        (cap u (sub hu))) (by
        intro C hC hn
        by_cases h : ∃ u ∈ C, X.Adj u v
        · obtain ⟨u,hu,huv⟩ := h
          refine ⟨u,hu,?_⟩
          have hlt : (near X (S.erase v) u).card < (near X S u).card := by
            apply Finset.card_lt_card
            refine ⟨near_mono sub,fun hs => ?_⟩
            have := hs (mem_near.mpr ⟨hv,huv⟩)
            simp [mem_near] at this
          have := cap u (sub (hC.1 hu))
          omega
        push Not at h
        obtain ⟨u,hu,hr⟩ := room C ⟨hC.1.trans sub,fun u hu w hw a =>
          hC.2 u hu w (Finset.mem_erase.mpr ⟨fun e => h u hu (e ▸ a),hw⟩) a⟩ hn
        exact ⟨u,hu,(Nat.add_le_add_right (Finset.card_le_card (near_mono sub)) _).trans_lt hr⟩)
    let bad : Finset (Fin 3) := (near X S v).image c ∪ if v ∈ M then {0} else ∅
    have hb : bad.card < 3 := by
      refine (Finset.card_union_le _ _).trans_lt (lt_of_le_of_lt ?_ hr)
      apply Nat.add_le_add Finset.card_image_le
      unfold mark
      split_ifs <;> simp
    obtain ⟨k,hk⟩ : ∃ k, k ∉ bad := by
      by_contra h
      push Not at h
      have : bad = Finset.univ := Finset.eq_univ_iff_forall.mpr h
      rw [this] at hb
      simp at hb
    have hk' : ∀ w ∈ S, X.Adj v w → c w ≠ k := fun w hw h e => hk (Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨w,mem_near.mpr ⟨hw,h⟩,e⟩))
    refine ⟨Function.update c v k,?_,?_⟩
    · intro u hu w hw h
      by_cases hu' : u = v
      · subst hu'
        rw [Function.update_self,Function.update_of_ne h.ne']
        exact (hk' w hw h).symm
      by_cases hw' : w = v
      · subst hw'
        rw [Function.update_self,Function.update_of_ne hu']
        exact hk' u hu h.symm
      rw [Function.update_of_ne hu',Function.update_of_ne hw']
      exact hc u (Finset.mem_erase.mpr ⟨hu',hu⟩) w (Finset.mem_erase.mpr ⟨hw',hw⟩) h
    intro u hu hM
    by_cases hu' : u = v
    · subst hu'
      rw [Function.update_self]
      rintro rfl
      exact hk (Finset.mem_union_right _ (by simp [hM]))
    rw [Function.update_of_ne hu']
    exact hm u (Finset.mem_erase.mpr ⟨hu',hu⟩) hM

theorem of_parts (h : ∀ x ∈ S, Good X (part X S x) M) : Good X S M := by
  choose! g hg hm using fun (P : Finset V) (hP : Good X P M) => hP
  refine ⟨fun u => g (part X S u) u,fun u hu w hw a => ?_,fun u hu => ?_⟩
  · have hw' := part_closed.2 u (mem_part hu) w hw a
    dsimp only
    rw [part_eq hu hw']
    exact hg _ (h u hu) u (mem_part hu) w hw' a
  exact hm _ (h u hu) u (mem_part hu)

/-- An obstruction is a connected part in which no vertex has room. -/
theorem stuck (bad : ¬ Good X S M) (cap : ∀ u ∈ S, (near X S u).card + mark M u ≤ 3) :
    ∃ x ∈ S, ¬ Good X (part X S x) M ∧
      ∀ u ∈ part X S x, (near X S u).card + mark M u = 3 := by
  by_contra h
  push Not at h
  refine bad (of_parts fun x hx => ?_)
  by_contra hb
  obtain ⟨u,hu,hr⟩ := h x hx hb
  have hP := part_closed (X:=X) (S:=S) (x:=x)
  refine hb (fill _ _ rfl (fun w hw => ?_) fun C hC hn => ?_)
  · rw [near_closed hP hw]
    exact cap w (hP.1 hw)
  rw [part_connected hx hC hn]
  refine ⟨u,hu,?_⟩
  rw [near_closed hP hu]
  exact lt_of_le_of_ne (cap u (hP.1 hu)) hr

theorem Good.mono (h : Good X S M) (hT : T ⊆ S) : Good X T M := by
  obtain ⟨c,hc,hm⟩ := h
  exact ⟨c,fun u hu w hw => hc u (hT hu) w (hT hw),fun u hu => hm u (hT hu)⟩

/-- Renaming one color to zero. -/
theorem good_of_color {c : V → Fin 3} (hc : Proper X S c) (k : Fin 3)
    (h : ∀ u ∈ S, u ∈ M → c u ≠ k) : Good X S M := by
  refine ⟨fun u => Equiv.swap k 0 (c u),fun u hu w hw a e => ?_,fun u hu hm e => ?_⟩
  · exact hc u hu w hw a ((Equiv.swap k 0).injective e)
  apply h u hu hm
  exact (Equiv.swap k 0).injective (e.trans (Equiv.swap_apply_left k 0).symm)

end RateCut.Cert.Subcubic
