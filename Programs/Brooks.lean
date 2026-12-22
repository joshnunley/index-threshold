import Programs.Greedy
import Mathlib.Combinatorics.SimpleGraph.Operations

/-! Brooks' theorem for maximum degree three, by induction on the number of vertices. -/

namespace RateCut.Cert.Subcubic
open scoped Classical

variable {V : Type} {X : SimpleGraph V} {S T C M K : Finset V} {u v w x y a b : V}

theorem perm : ∀ p q r s : Fin 3, p ≠ q → r ≠ s →
    ∃ σ : Equiv.Perm (Fin 3), σ p = r ∧ σ q = s := by decide

theorem free_color (F : Finset (Fin 3)) (h : F.card ≤ 2) : ∃ k, k ∉ F := by
  by_contra hk
  push Not at hk
  rw [Finset.eq_univ_iff_forall.mpr hk] at h
  simp at h

/-- What the induction knows about smaller sets. -/
def Below (V : Type) (n : ℕ) : Prop := ∀ (X : SimpleGraph V) (S : Finset V), S.card < n →
  (∀ u ∈ S, (near X S u).card ≤ 3) → (∀ Q ⊆ S, ¬ X.IsNClique 4 Q) → ∃ c, Proper X S c

/-- The connected cubic set T and the bad part K after two neighbors a,b of v get one color. -/
structure Split (X : SimpleGraph V) (T K : Finset V) (v a b : V) : Prop where
  ih : Below V T.card
  cubic : ∀ u ∈ T, (near X T u).card ≤ 3
  free : ∀ Q ⊆ T, ¬ X.IsNClique 4 Q
  none : ¬ ∃ c, Proper X T c
  hv : v ∈ T
  ha : a ∈ T
  hb : b ∈ T
  va : X.Adj v a
  vb : X.Adj v b
  ab : a ≠ b
  nab : ¬ X.Adj a b
  sub : K ⊆ T
  hvK : v ∉ K
  haK : a ∉ K
  hbK : b ∉ K
  closed : ∀ u ∈ K, ∀ w ∈ T, X.Adj u w → w ∈ K ∨ w = a ∨ w = b
  both : ∀ u ∈ K, X.Adj u a → ¬ X.Adj u b
  bad : ∀ (c : V → Fin 3) (k : Fin 3), Proper X K c →
    ¬ ∀ u ∈ K, (X.Adj a u ∨ X.Adj b u) → c u ≠ k

theorem Split.symm (h : Split X T K v a b) : Split X T K v b a where
  ih := h.ih
  cubic := h.cubic
  free := h.free
  none := h.none
  hv := h.hv
  ha := h.hb
  hb := h.ha
  va := h.vb
  vb := h.va
  ab := h.ab.symm
  nab := fun e => h.nab e.symm
  sub := h.sub
  hvK := h.hvK
  haK := h.hbK
  hbK := h.haK
  closed := fun u hu w hw e => by
    rcases h.closed u hu w hw e with h | h | h
    · exact .inl h
    · exact .inr (.inr h)
    · exact .inr (.inl h)
  both := fun u hu hb ha => h.both u hu ha hb
  bad := fun c k hc hk => h.bad c k hc fun u hu e => hk u hu e.symm

theorem Below.small {n : ℕ} (h : Below V n) (hS : S.card < n) (hT : S ⊆ T)
    (cubic : ∀ u ∈ T, (near X T u).card ≤ 3) (free : ∀ Q ⊆ T, ¬ X.IsNClique 4 Q) :
    ∃ c, Proper X S c :=
  h X S hS (fun u hu => (Finset.card_le_card (near_mono hT)).trans (cubic u (hT hu)))
    fun Q hQ => free Q (hQ.trans hT)

theorem Split.arms (h : Split X T K v a b) : (near X K a).card ≤ 2 := by
  have : near X K a ⊆ (near X T a).erase v := by
    intro u hu
    rw [mem_near] at hu
    rw [Finset.mem_erase,mem_near]
    exact ⟨fun e => h.hvK (e ▸ hu.1),h.sub hu.1,hu.2⟩
  have hc := Finset.card_le_card this
  rw [Finset.card_erase_of_mem (mem_near.mpr ⟨h.hv,h.va.symm⟩)] at hc
  have := h.cubic a h.ha
  omega

theorem Split.lt (h : Split X T K v a b) : (insert a (insert b K)).card < T.card := by
  apply Finset.card_lt_card
  refine ⟨?_,fun hs => ?_⟩
  · intro u hu
    simp only [Finset.mem_insert] at hu
    rcases hu with rfl | rfl | hu
    exacts [h.ha,h.hb,h.sub hu]
  have := hs h.hv
  simp only [Finset.mem_insert] at this
  rcases this with e | e | e
  exacts [h.va.ne e,h.vb.ne e,h.hvK e]

/-- Both arms reach K. -/
theorem Split.reach (h : Split X T K v a b) : (near X K b).Nonempty := by
  by_contra hn
  rw [Finset.not_nonempty_iff_eq_empty] at hn
  have sub : insert a K ⊆ T := Finset.insert_subset h.ha h.sub
  obtain ⟨c,hc⟩ := h.ih.small (S:=insert a K) (lt_of_le_of_lt (Finset.card_le_card
    (Finset.insert_subset_insert a (Finset.subset_insert b K))) h.lt) sub h.cubic h.free
  refine h.bad c (c a) (fun u hu w hw => hc u (Finset.mem_insert_of_mem hu) w
    (Finset.mem_insert_of_mem hw)) fun u hu e => ?_
  rcases e with e | e
  · exact hc u (Finset.mem_insert_of_mem hu) a (Finset.mem_insert_self _ _) e.symm
  have : u ∈ near X K b := mem_near.mpr ⟨hu,e⟩
  simp [hn] at this

/-- One arm meets K twice. -/
theorem Split.two (h : Split X T K v a b) :
    (near X K a).card = 2 ∨ (near X K b).card = 2 := by
  by_contra hn
  push Not at hn
  have ha := h.arms
  have hb := h.symm.arms
  have lt : K.card < T.card := lt_of_le_of_lt (Finset.card_le_card
    ((Finset.subset_insert b K).trans (Finset.subset_insert a _))) h.lt
  obtain ⟨c,hc⟩ := h.ih.small lt h.sub h.cubic h.free
  obtain ⟨k,hk⟩ := free_color ((near X K a ∪ near X K b).image c) (by
    refine Finset.card_image_le.trans ((Finset.card_union_le _ _).trans ?_)
    omega)
  refine h.bad c k hc fun u hu e he => hk ?_
  refine Finset.mem_image.mpr ⟨u,?_,he⟩
  rw [Finset.mem_union,mem_near,mem_near]
  tauto

theorem edge_iff (hab : a ≠ b) : (X ⊔ SimpleGraph.edge a b).Adj x y ↔
    X.Adj x y ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
  rw [SimpleGraph.sup_adj,SimpleGraph.edge_adj]
  constructor
  · rintro (h | ⟨h,_⟩)
    · exact .inl h
    · tauto
  rintro (h | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
  · exact .inl h
  · exact .inr ⟨.inl ⟨rfl,rfl⟩,hab⟩
  · exact .inr ⟨.inr ⟨rfl,rfl⟩,hab.symm⟩

/-- A coloring of K with a and b that separates a from b. -/
theorem Split.apart (h : Split X T K v a b) :
    ∃ c, Proper X (insert a (insert b K)) c ∧ c a ≠ c b := by
  set K' := insert a (insert b K) with hK'
  have ha : a ∈ K' := by simp [hK']
  have hb : b ∈ K' := by simp [hK']
  have sub : K' ⊆ T := by
    intro u hu
    simp only [hK',Finset.mem_insert] at hu
    rcases hu with rfl | rfl | hu
    exacts [h.ha,h.hb,h.sub hu]
  have old {u : V} (hu : u ∈ K') (ha : u ≠ a) (hb : u ≠ b) : u ∈ K := by
    simp only [hK',Finset.mem_insert] at hu
    tauto
  have arm {a b : V} (hab : a ≠ b) (nab : ¬ X.Adj a b) (hs : ∀ u ∈ K', u ≠ a → u ≠ b → u ∈ K)
      (h2 : (near X K a).card ≤ 2) : (near (X ⊔ SimpleGraph.edge a b) K' a).card ≤ 3 := by
    have : near (X ⊔ SimpleGraph.edge a b) K' a ⊆ insert b (near X K a) := by
      intro u hu
      rw [mem_near,edge_iff hab] at hu
      rw [Finset.mem_insert,mem_near]
      by_cases hub : u = b
      · exact .inl hub
      obtain ⟨hu,e | e | e⟩ := hu
      · exact .inr ⟨hs u hu e.ne' hub,e⟩
      · exact .inl e.2
      · exact absurd e.1 hab
    have := Finset.card_le_card this
    have := Finset.card_insert_le b (near X K a)
    omega
  obtain ⟨c,hc⟩ := h.ih (X ⊔ SimpleGraph.edge a b) K' h.lt (by
    intro u hu
    by_cases hua : u = a
    · subst hua
      exact arm h.ab h.nab (fun _ hu ha hb => old hu ha hb) h.arms
    by_cases hub : u = b
    · subst hub
      rw [SimpleGraph.edge_comm]
      exact arm h.ab.symm (fun e => h.nab e.symm) (fun _ hu hb ha => old hu ha hb) h.symm.arms
    refine le_trans (Finset.card_le_card ?_) (h.cubic u (sub hu))
    intro w hw
    rw [mem_near,edge_iff h.ab] at hw
    rw [mem_near]
    refine ⟨sub hw.1,?_⟩
    tauto) (by
    intro Q hQ hq
    by_cases hab : a ∈ Q ∧ b ∈ Q
    · have : ((Q.erase a).erase b).Nonempty := by
        rw [← Finset.card_pos,Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h.ab.symm,hab.2⟩),
          Finset.card_erase_of_mem hab.1,hq.card_eq]
        decide
      obtain ⟨u,hu⟩ := this
      simp only [Finset.mem_erase] at hu
      have ea := hq.isClique hu.2.2 hab.1 hu.2.1
      have eb := hq.isClique hu.2.2 hab.2 hu.1
      rw [edge_iff h.ab] at ea eb
      exact h.both u (old (hQ hu.2.2) hu.2.1 hu.1) (by tauto) (by tauto)
    refine h.free Q (hQ.trans sub) ⟨fun p hp q hq' hpq => ?_,hq.card_eq⟩
    have := hq.isClique hp hq' hpq
    rw [edge_iff h.ab] at this
    rcases this with e | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact e
    · exact absurd ⟨hp,hq'⟩ hab
    · exact absurd ⟨hq',hp⟩ hab)
  refine ⟨c,fun u hu w hw e => hc u hu w hw ((edge_iff h.ab).mpr (.inl e)),?_⟩
  exact hc a ha b hb ((edge_iff h.ab).mpr (.inr (.inl ⟨rfl,rfl⟩)))

theorem Split.false_of_two (h : Split X T K v a b) (h2 : (near X K a).card = 2) : False := by
  have only {w : V} (hw : w ∈ T) (e : X.Adj a w) : w ∈ K ∨ w = v := by
    by_contra hn
    push Not at hn
    have : insert w (insert v (near X K a)) ⊆ near X T a := by
      intro u hu
      simp only [Finset.mem_insert] at hu
      rw [mem_near]
      rcases hu with rfl | rfl | hu
      · exact ⟨hw,e⟩
      · exact ⟨h.hv,h.va.symm⟩
      · exact ⟨h.sub (mem_near.mp hu).1,(mem_near.mp hu).2⟩
    have hc := Finset.card_le_card this
    rw [Finset.card_insert_of_notMem (by simp [mem_near,hn.1,hn.2]),
      Finset.card_insert_of_notMem (by simp [mem_near,h.hvK]),h2] at hc
    have := h.cubic a h.ha
    omega
  obtain ⟨c₁,h₁,hne⟩ := h.apart
  obtain ⟨c₂,h₂⟩ := h.ih.small (S:=(T \ K).erase a) (Finset.card_lt_card
    ⟨(Finset.erase_subset _ _).trans Finset.sdiff_subset,fun hs => by
      have := hs h.ha
      simp at this⟩) ((Finset.erase_subset _ _).trans Finset.sdiff_subset) h.cubic h.free
  have inR {w : V} (hw : w ∈ T) (h1 : ¬ (w ∈ K ∨ w = a)) : w ∈ (T \ K).erase a := by
    rw [Finset.mem_erase,Finset.mem_sdiff]
    tauto
  obtain ⟨k,hk⟩ := free_color {c₂ v,c₂ b} Finset.card_le_two
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hk
  obtain ⟨σ,hσa,hσb⟩ := perm _ _ _ _ hne hk.2
  have cross {u w : V} (hu : u ∈ K ∨ u = a) (hw : w ∈ T) (hw' : ¬ (w ∈ K ∨ w = a))
      (e : X.Adj u w) : σ (c₁ u) ≠ c₂ w := by
    rcases hu with hu | rfl
    · rcases h.closed u hu w hw e with r | r | r
      · exact absurd (.inl r) hw'
      · exact absurd (.inr r) hw'
      subst r
      rw [← hσb]
      exact fun he => h₁ u (by simp [hu]) w (by simp) e (σ.injective he)
    rcases only hw e with r | r
    · exact absurd (.inl r) hw'
    subst r
    rw [hσa]
    exact hk.1
  refine h.none ⟨fun u => if u ∈ K ∨ u = a then σ (c₁ u) else c₂ u,?_⟩
  intro u hu w hw e
  dsimp only
  split_ifs with p q q
  · refine fun he => h₁ u ?_ w ?_ e (σ.injective he)
    · rcases p with p | p <;> simp [p]
    · rcases q with q | q <;> simp [q]
  · exact cross p hw q e
  · exact (cross q hu p e.symm).symm
  · exact h₂ u (inR hu p) w (inR hw q) e

theorem Split.false (h : Split X T K v a b) : False := by
  rcases h.two with h2 | h2
  · exact h.false_of_two h2
  · exact h.symm.false_of_two h2

theorem brooks (n : ℕ) : Below V n := by
  induction n with
  | zero => intro X S h; omega
  | succ n ih =>
    intro X S hS cubic free
    by_contra none
    have weak {P : Finset V} (h : ∃ c, Proper X P c) : Good X P ∅ := by
      obtain ⟨c,hc⟩ := h
      exact ⟨c,hc,by simp⟩
    obtain ⟨v,hvS,bad,tight⟩ := stuck (X:=X) (S:=S) (M:=∅)
      (fun ⟨c,hc,_⟩ => none ⟨c,hc⟩) (by simpa [mark] using cubic)
    have hP := part_closed (X:=X) (S:=S) (x:=v)
    set T := part X S v with hT
    have hv : v ∈ T := mem_part hvS
    have below : Below V T.card := fun X' S' h => ih X' S' (by
      have := Finset.card_le_card hP.1
      omega)
    have cubicT : ∀ u ∈ T, (near X T u).card ≤ 3 := fun u hu => by
      rw [near_closed hP hu]
      exact cubic u (hP.1 hu)
    have freeT : ∀ Q ⊆ T, ¬ X.IsNClique 4 Q := fun Q hQ => free Q (hQ.trans hP.1)
    have noneT : ¬ ∃ c, Proper X T c := fun h => bad (weak h)
    have deg : (near X T v).card = 3 := by
      rw [near_closed hP hv]
      simpa [mark] using tight v hv
    have pair : ∃ a ∈ near X T v, ∃ b ∈ near X T v, a ≠ b ∧ ¬ X.Adj a b := by
      by_contra h
      push Not at h
      refine freeT (insert v (near X T v)) (Finset.insert_subset hv (Finset.filter_subset _ _))
        ⟨?_,?_⟩
      · intro p hp q hq hpq
        simp only [Finset.coe_insert,Set.mem_insert_iff,Finset.mem_coe] at hp hq
        rcases hp with rfl | hp <;> rcases hq with rfl | hq
        · exact absurd rfl hpq
        · exact (mem_near.mp hq).2
        · exact (mem_near.mp hp).2.symm
        · exact h p hp q hq hpq
      rw [Finset.card_insert_of_notMem (by simp [mem_near]),deg]
    obtain ⟨a,ha,b,hb,ab,nab⟩ := pair
    rw [mem_near] at ha hb
    set W := (T.erase a).erase b with hW
    set M := T.filter fun u => X.Adj a u ∨ X.Adj b u with hM
    have memW {u : V} : u ∈ W ↔ u ≠ b ∧ u ≠ a ∧ u ∈ T := by simp [hW]
    have markM {u : V} : u ∈ M ↔ u ∈ T ∧ (X.Adj a u ∨ X.Adj b u) := by simp [hM]
    have nearW (u : V) : near X W u = ((near X T u).erase a).erase b := by
      ext w
      simp only [mem_near,memW,Finset.mem_erase]
      tauto
    have badW : ¬ Good X W M := by
      rintro ⟨c,hc,hm⟩
      refine noneT ⟨fun u => if u = a ∨ u = b then 0 else c u,fun u hu w hw e => ?_⟩
      dsimp only
      split_ifs with p q q
      · exfalso
        rcases p with rfl | rfl <;> rcases q with rfl | rfl
        exacts [e.ne rfl,nab e,nab e.symm,e.ne rfl]
      · refine (hm w (memW.mpr (by tauto)) (markM.mpr ⟨hw,?_⟩)).symm
        rcases p with rfl | rfl
        exacts [.inl e,.inr e]
      · refine hm u (memW.mpr (by tauto)) (markM.mpr ⟨hu,?_⟩)
        rcases q with rfl | rfl
        exacts [.inl e.symm,.inr e.symm]
      · exact hc u (memW.mpr (by tauto)) w (memW.mpr (by tauto)) e
    have two {u : V} (hu : u ∈ T) (ua : X.Adj u a) (ub : X.Adj u b) :
        (near X W u).card + mark M u ≤ 2 := by
      rw [nearW,Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ab.symm,mem_near.mpr ⟨hb.1,ub⟩⟩),
        Finset.card_erase_of_mem (mem_near.mpr ⟨ha.1,ua⟩)]
      have := cubicT u hu
      have : mark M u ≤ 1 := by unfold mark; split_ifs <;> simp
      omega
    obtain ⟨y,hy,badK,tightK⟩ := stuck badW (by
      intro u hu
      have huT := (memW.mp hu).2.2
      have := cubicT u huT
      by_cases hm : u ∈ M
      · rw [mark_mem hm]
        have lt : (near X W u).card < (near X T u).card := by
          apply Finset.card_lt_card
          refine ⟨fun w hw => mem_near.mpr ⟨(memW.mp (mem_near.mp hw).1).2.2,(mem_near.mp hw).2⟩,
            fun hs => ?_⟩
          rcases (markM.mp hm).2 with e | e
          · have := memW.mp (mem_near.mp (hs (mem_near.mpr ⟨ha.1,e.symm⟩))).1
            exact this.2.1 rfl
          · have := memW.mp (mem_near.mp (hs (mem_near.mpr ⟨hb.1,e.symm⟩))).1
            exact this.1 rfl
        omega
      rw [mark_not hm]
      refine le_trans (Finset.card_le_card (near_mono fun w hw => (memW.mp hw).2.2)) this)
    have hK := part_closed (X:=X) (S:=W) (x:=y)
    set K := part X W y with hKd
    have inT {u : V} (hu : u ∈ K) : u ∈ T := (memW.mp (hK.1 hu)).2.2
    have both : ∀ u ∈ K, X.Adj u a → ¬ X.Adj u b := fun u hu ua ub => by
      have := tightK u hu
      have := two (inT hu) ua ub
      omega
    exact Split.false (X:=X) (T:=T) (K:=K) (v:=v) (a:=a) (b:=b) {
      ih := below
      cubic := cubicT
      free := freeT
      none := noneT
      hv := hv
      ha := ha.1
      hb := hb.1
      va := ha.2
      vb := hb.2
      ab := ab
      nab := nab
      sub := fun _ => inT
      hvK := fun h => both v h ha.2 hb.2
      haK := fun h => (memW.mp (hK.1 h)).2.1 rfl
      hbK := fun h => (memW.mp (hK.1 h)).1 rfl
      closed := fun u hu w hw e => by
        by_cases h : w = a ∨ w = b
        · exact .inr h
        exact .inl (hK.2 u hu w (memW.mpr (by tauto)) e)
      both := both
      bad := fun c k hc hk => badK (good_of_color hc k fun u hu hm =>
        hk u hu (markM.mp hm).2) }

/-- Brooks' theorem for maximum degree three inside a finite set. -/
theorem three_colors (cubic : ∀ u ∈ S, (near X S u).card ≤ 3)
    (free : ∀ Q ⊆ S, ¬ X.IsNClique 4 Q) : ∃ c, Proper X S c :=
  brooks (S.card+1) X S (Nat.lt_succ_self _) cubic free

end RateCut.Cert.Subcubic
