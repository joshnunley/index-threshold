import Programs.Brooks

/-! In a nonempty triangle-free set of maximum degree three some vertex can be deleted so that the
    rest has a three-coloring which is constant on the neighbors of that vertex. Any vertex of a
    four-cycle works, and every vertex works if there is no four-cycle. -/

namespace RateCut.Cert.Subcubic
open scoped Classical

variable {V : Type} {X : SimpleGraph V} {S T C M K : Finset V} {u v w x y z a b : V}

def Sparse (X : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, X.Adj a b → X.Adj b c → ¬ X.Adj a c

/-- At most three marks can be avoided, by Brooks' theorem with one new vertex. -/
theorem few (hz : z ∉ K) (cap : ∀ u ∈ K, (near X K u).card + mark M u ≤ 3)
    (free : Sparse X K) (h : (K.filter (· ∈ M)).card ≤ 3) : Good X K M := by
  let Y : SimpleGraph V := {
    Adj := fun p q => (p ∈ K ∧ q ∈ K ∧ X.Adj p q) ∨ (p = z ∧ q ∈ K ∧ q ∈ M) ∨
      (q = z ∧ p ∈ K ∧ p ∈ M)
    symm := ⟨by
      rintro p q (⟨a,b,c⟩ | h | h)
      · exact .inl ⟨b,a,c.symm⟩
      · exact .inr (.inr h)
      · exact .inr (.inl h)⟩
    loopless := ⟨by
      rintro p (⟨_,_,h⟩ | ⟨rfl,h,_⟩ | ⟨rfl,h,_⟩)
      exacts [h.ne rfl,hz h,hz h]⟩ }
  have adj {p q : V} : Y.Adj p q ↔ (p ∈ K ∧ q ∈ K ∧ X.Adj p q) ∨ (p = z ∧ q ∈ K ∧ q ∈ M) ∨
      (q = z ∧ p ∈ K ∧ p ∈ M) := Iff.rfl
  obtain ⟨c,hc⟩ := three_colors (X:=Y) (S:=insert z K) (by
    intro u hu
    by_cases hu' : u = z
    · subst hu'
      refine le_trans (Finset.card_le_card fun w hw => ?_) h
      rw [mem_near,adj] at hw
      rw [Finset.mem_filter]
      rcases hw.2 with e | e | e
      exacts [absurd e.1 hz,e.2,absurd e.2.1 hz]
    have huK := (Finset.mem_insert.mp hu).resolve_left hu'
    refine le_trans ?_ (cap u huK)
    by_cases hm : u ∈ M
    · rw [mark_mem hm]
      refine le_trans (Finset.card_le_card (t:=insert z (near X K u)) fun w hw => ?_)
        (Finset.card_insert_le _ _)
      rw [mem_near,adj] at hw
      rw [Finset.mem_insert,mem_near]
      tauto
    rw [mark_not hm]
    refine Finset.card_le_card fun w hw => ?_
    rw [mem_near,adj] at hw
    rw [mem_near]
    tauto) (by
    intro Q hQ hq
    have h3 : 2 < (Q.erase z).card := by
      have := Finset.pred_card_le_card_erase (s:=Q) (a:=z)
      rw [hq.card_eq] at this
      omega
    obtain ⟨p,q,r,hp,hq',hr,pq,pr,qr⟩ := Finset.two_lt_card_iff.mp h3
    rw [Finset.mem_erase] at hp hq' hr
    have step {s t : V} (hs : s ≠ z ∧ s ∈ Q) (ht : t ≠ z ∧ t ∈ Q) (st : s ≠ t) :
        s ∈ K ∧ t ∈ K ∧ X.Adj s t := by
      have := hq.isClique hs.2 ht.2 st
      rw [adj] at this
      tauto
    have e1 := step hp hq' pq
    have e2 := step hq' hr qr
    exact free p e1.1 q e1.2.1 r e2.2.1 e1.2.2 e2.2.2 (step hp hr pr).2.2)
  refine good_of_color (fun u hu w hw e => hc u (by simp [hu]) w (by simp [hw])
    (adj.mpr (.inl ⟨hu,hw,e⟩))) (c z) fun u hu hm => ?_
  exact hc u (by simp [hu]) z (by simp) (adj.mpr (.inr (.inr ⟨rfl,hu,hm⟩)))

theorem Sparse.mono (h : Sparse X S) (hT : T ⊆ S) : Sparse X T :=
  fun a ha b hb c hc => h a (hT ha) b (hT hb) c (hT hc)

/-- The other neighbor of a vertex with two neighbors. -/
theorem other (h : (near X T u).card = 2) (hw : w ∈ near X T u) :
    ∃ y ∈ T, y ≠ w ∧ X.Adj u y ∧ ∀ s ∈ T, X.Adj u s → s = w ∨ s = y := by
  have : ((near X T u).erase w).card = 1 := by rw [Finset.card_erase_of_mem hw,h]
  obtain ⟨y,hy⟩ := Finset.card_eq_one.mp this
  have hy' : y ∈ (near X T u).erase w := by simp [hy]
  rw [Finset.mem_erase,mem_near] at hy'
  refine ⟨y,hy'.2.1,hy'.1,hy'.2.2,fun s hs e => ?_⟩
  by_contra hn
  push Not at hn
  have : s ∈ (near X T u).erase w := Finset.mem_erase.mpr ⟨hn.1,mem_near.mpr ⟨hs,e⟩⟩
  rw [hy,Finset.mem_singleton] at this
  exact hn.2 this

/-- A connected part T after deleting v and its neighbors N, with no room anywhere. -/
structure Rest (X : SimpleGraph V) (S N T M : Finset V) (v : V) : Prop where
  cubic : ∀ u ∈ S, (near X S u).card ≤ 3
  free : Sparse X S
  hv : v ∈ S
  nbr : N = near X S v
  sub : T ⊆ S
  hvT : v ∉ T
  hNT : ∀ a ∈ N, a ∉ T
  marks : ∀ u ∈ T, u ∈ M ↔ ∃ a ∈ N, X.Adj u a
  conn : ∀ C, Closed X T C → C.Nonempty → C = T
  some : T.Nonempty
  tight : ∀ u ∈ T, (near X T u).card + mark M u = 3
  bad : ¬ Good X T M
  once : ∀ u ∈ T, ∀ a ∈ N, ∀ b ∈ N, X.Adj u a → X.Adj u b → a = b
  choice : (∃ a ∈ N, ∃ b ∈ N, ∃ u ∈ S, a ≠ b ∧ u ≠ v ∧ X.Adj a u ∧ X.Adj u b) ∨
    ∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, ∀ s ∈ S, p ≠ r → q ≠ s →
      X.Adj p q → X.Adj q r → X.Adj r s → ¬ X.Adj s p

variable {N : Finset V}

theorem Rest.inS (h : Rest X S N T M v) (hu : u ∈ T) : u ∈ S := h.sub hu

theorem Rest.four (h : Rest X S N T M v) : 4 ≤ (T.filter (· ∈ M)).card := by
  by_contra hn
  exact h.bad (few h.hvT (fun u hu => (h.tight u hu).le) (h.free.mono h.sub) (by omega))

theorem Rest.arm (h : Rest X S N T M v) (ha : a ∈ N) : (near X T a).card ≤ 2 := by
  rw [h.nbr,mem_near] at ha
  have : near X T a ⊆ (near X S a).erase v := fun u hu => by
    rw [mem_near] at hu
    exact Finset.mem_erase.mpr ⟨fun e => h.hvT (e ▸ hu.1),mem_near.mpr ⟨h.sub hu.1,hu.2⟩⟩
  have := Finset.card_le_card this
  rw [Finset.card_erase_of_mem (mem_near.mpr ⟨h.hv,ha.2.symm⟩)] at this
  have := h.cubic a ha.1
  omega

theorem Rest.width (h : Rest X S N T M v) : N.card ≤ 3 := h.nbr ▸ h.cubic v h.hv

theorem Rest.six (h : Rest X S N T M v) : (T.filter (· ∈ M)).card ≤ 6 := by
  have : T.filter (· ∈ M) ⊆ N.biUnion (near X T) := by
    intro u hu
    rw [Finset.mem_filter] at hu
    obtain ⟨a,ha,e⟩ := (h.marks u hu.1).mp hu.2
    exact Finset.mem_biUnion.mpr ⟨a,ha,mem_near.mpr ⟨hu.1,e.symm⟩⟩
  have := (Finset.card_le_card this).trans (Finset.card_biUnion_le_card_mul N (near X T) 2
    fun a ha => h.arm ha)
  have := h.width
  omega

/-- A four-cycle anywhere leaves at most four marks, by the choice of v. -/
theorem Rest.square (h : Rest X S N T M v) {p q r s : V} (hp : p ∈ S) (hq : q ∈ S) (hr : r ∈ S)
    (hs : s ∈ S) (pr : p ≠ r) (qs : q ≠ s) (pq : X.Adj p q) (qr : X.Adj q r) (rs : X.Adj r s)
    (sp : X.Adj s p) : (T.filter (· ∈ M)).card ≤ 4 := by
  obtain ⟨a,ha,b,hb,u,hu,ab,uv,au,ub⟩ := h.choice.resolve_right fun hn =>
    hn p hp q hq r hr s hs pr qs pq qr rs sp
  have huT : u ∉ T := fun hT => ab (h.once u hT a ha b hb au.symm ub)
  have one {a : V} (ha : a ∈ N) (au : X.Adj a u) : (near X T a).card ≤ 1 := by
    rw [h.nbr,mem_near] at ha
    have : near X T a ⊆ ((near X S a).erase v).erase u := fun w hw => by
      rw [mem_near] at hw
      exact Finset.mem_erase.mpr ⟨fun e => huT (e ▸ hw.1),Finset.mem_erase.mpr
        ⟨fun e => h.hvT (e ▸ hw.1),mem_near.mpr ⟨h.sub hw.1,hw.2⟩⟩⟩
    have := Finset.card_le_card this
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨uv,mem_near.mpr ⟨hu,au⟩⟩),
      Finset.card_erase_of_mem (mem_near.mpr ⟨h.hv,ha.2.symm⟩)] at this
    have := h.cubic a ha.1
    omega
  have sub : T.filter (· ∈ M) ⊆
      near X T a ∪ (near X T b ∪ ((N.erase a).erase b).biUnion (near X T)) := by
    intro w hw
    rw [Finset.mem_filter] at hw
    obtain ⟨d,hd,e⟩ := (h.marks w hw.1).mp hw.2
    have hw' : w ∈ near X T d := mem_near.mpr ⟨hw.1,e.symm⟩
    simp only [Finset.mem_union,Finset.mem_biUnion,Finset.mem_erase]
    by_cases da : d = a
    · exact .inl (da ▸ hw')
    by_cases db : d = b
    · exact .inr (.inl (db ▸ hw'))
    exact .inr (.inr ⟨d,⟨db,da,hd⟩,hw'⟩)
  have h1 := one ha au
  have h2 := one hb ub.symm
  have h3 := Finset.card_biUnion_le_card_mul ((N.erase a).erase b) (near X T) 2 fun d hd =>
    h.arm (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hd))
  rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ab.symm,hb⟩),
    Finset.card_erase_of_mem ha] at h3
  have := h.width
  have := (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left (Finset.card_union_le _ _) _))
  omega

theorem Rest.pair (h : Rest X S N T M v) (hu : u ∈ T) (hm : u ∈ M) : (near X T u).card = 2 := by
  have := h.tight u hu
  rw [mark_mem hm] at this
  omega

/-- Some vertex of T is unmarked. -/
theorem Rest.plain (h : Rest X S N T M v) : ∃ z ∈ T, z ∉ M := by
  by_contra all
  push Not at all
  have hU : T.filter (· ∈ M) = T := Finset.filter_true_of_mem all
  have card4 := h.four
  have card6 := h.six
  have sq := fun p q r s => h.square (p:=p) (q:=q) (r:=r) (s:=s)
  rw [hU] at card4 card6 sq
  have tri {a b c : V} (ha : a ∈ T) (hb : b ∈ T) (hc : c ∈ T) :=
    h.free a (h.sub ha) b (h.sub hb) c (h.sub hc)
  have deg {u : V} (hu : u ∈ T) := h.pair hu (all u hu)
  have next {u w : V} (hu : u ∈ T) (hw : w ∈ T) (e : X.Adj u w) :=
    other (deg hu) (mem_near.mpr ⟨hw,e⟩)
  have paint (P : V → Prop) (hP : ∀ u ∈ T, ∀ w ∈ T, X.Adj u w → (P u ↔ ¬ P w)) : False := by
    refine h.bad ⟨fun u => if P u then 1 else 2,fun u hu w hw e => ?_,fun u _ _ => ?_⟩
    · have := hP u hu w hw e
      by_cases hw' : P w <;> simp_all
    · dsimp only
      split_ifs <;> decide
  obtain ⟨p0,h0⟩ := h.some
  obtain ⟨p1,hp1⟩ : (near X T p0).Nonempty := by
    rw [← Finset.card_pos,deg h0]
    decide
  rw [mem_near] at hp1
  obtain ⟨h1,e01⟩ := hp1
  obtain ⟨q1,k1,q1p1,f01,only0⟩ := next h0 h1 e01
  obtain ⟨p2,h2,p2p0,e12,only1⟩ := next h1 h0 e01.symm
  obtain ⟨q2,k2,q2p0,f12,onlyq1⟩ := next k1 h0 f01.symm
  have n11 : ¬ X.Adj p1 q1 := fun e => tri h1 k1 h0 e f01.symm e01.symm
  by_cases e22 : p2 = q2
  · subst e22
    obtain ⟨y,hy,yp1,e2y,only2⟩ := next h2 h1 e12.symm
    have hyq : q1 = y := (only2 q1 k1 f12.symm).resolve_left q1p1
    subst hyq
    have full := h.conn {p0,p1,q1,p2} ⟨by
      intro u hu
      simp only [Finset.mem_insert,Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl <;> assumption,by
      intro u hu w hw e
      simp only [Finset.mem_insert,Finset.mem_singleton] at hu ⊢
      rcases hu with rfl | rfl | rfl | rfl
      · have := only0 w hw e; tauto
      · have := only1 w hw e; tauto
      · have := onlyq1 w hw e; tauto
      · have := only2 w hw e; tauto⟩ ⟨p0,by simp⟩
    refine paint (fun u => u = p0 ∨ u = p2) fun u hu w hw e => ?_
    rw [← full] at hu
    simp only [Finset.mem_insert,Finset.mem_singleton] at hu
    have a1 := e01.ne
    have a2 := f01.ne
    have a3 := e12.ne
    have a4 := f12.ne
    rcases hu with rfl | rfl | rfl | rfl
    · rcases only0 w hw e with rfl | rfl <;> grind
    · rcases only1 w hw e with rfl | rfl <;> grind
    · rcases onlyq1 w hw e with rfl | rfl <;> grind
    · rcases only2 w hw e with rfl | rfl <;> grind
  obtain ⟨p3,h3,p3p1,e23,only2⟩ := next h2 h1 e12.symm
  obtain ⟨q3,k3,q3q1,f23,onlyq2⟩ := next k2 k1 f12.symm
  have b1 := e01.ne
  have b2 := f01.ne
  have b3 := e12.ne
  have b4 := f12.ne
  have b5 := e23.ne
  have b6 := f23.ne
  have p2q1 : p2 ≠ q1 := fun e => n11 (e ▸ e12)
  have q2p1 : q2 ≠ p1 := fun e => n11 (e ▸ f12).symm
  by_cases e32 : p3 = q2
  · subst e32
    have hq : p2 = q3 := (onlyq2 p2 h2 e23.symm).resolve_left p2q1
    subst hq
    have full := h.conn {p0,p1,q1,p2,p3} ⟨by
      intro u hu
      simp only [Finset.mem_insert,Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl | rfl <;> assumption,by
      intro u hu w hw e
      simp only [Finset.mem_insert,Finset.mem_singleton] at hu ⊢
      rcases hu with rfl | rfl | rfl | rfl | rfl
      · have := only0 w hw e; tauto
      · have := only1 w hw e; tauto
      · have := onlyq1 w hw e; tauto
      · have := only2 w hw e; tauto
      · have := onlyq2 w hw e; tauto⟩ ⟨p0,by simp⟩
    have card5 : T.card = 5 := by
      rw [← full]
      rw [Finset.card_insert_of_notMem (by simp; grind),
        Finset.card_insert_of_notMem (by simp; grind),
        Finset.card_insert_of_notMem (by simp; grind),
        Finset.card_insert_of_notMem (by simp; grind),Finset.card_singleton]
    have link : ∀ s ∈ T, ∀ t ∈ T, s ≠ t → X.Adj s t ∨ ∃ m ∈ T, X.Adj s m ∧ X.Adj m t := by
      have c1 := e01.symm
      have c2 := f01.symm
      have c3 := e12.symm
      have c4 := f12.symm
      have c5 := e23.symm
      intro s hs t ht st
      rw [← full] at hs ht
      simp only [Finset.mem_insert,Finset.mem_singleton] at hs ht
      rcases hs with rfl | rfl | rfl | rfl | rfl <;>
        rcases ht with rfl | rfl | rfl | rfl | rfl <;>
        first
        | exact absurd rfl st
        | exact .inl (by assumption)
        | exact .inr ⟨p0,h0,by assumption,by assumption⟩
        | exact .inr ⟨p1,h1,by assumption,by assumption⟩
        | exact .inr ⟨q1,k1,by assumption,by assumption⟩
        | exact .inr ⟨p2,h2,by assumption,by assumption⟩
        | exact .inr ⟨p3,h3,by assumption,by assumption⟩
    obtain ⟨a,ha,two⟩ : ∃ a ∈ N, 1 < (near X T a).card := by
      by_contra hn
      push Not at hn
      have : T ⊆ N.biUnion (near X T) := by
        intro u hu
        obtain ⟨a,ha,e⟩ := (h.marks u hu).mp (all u hu)
        exact Finset.mem_biUnion.mpr ⟨a,ha,mem_near.mpr ⟨hu,e.symm⟩⟩
      have := (Finset.card_le_card this).trans
        (Finset.card_biUnion_le_card_mul N (near X T) 1 hn)
      have := h.width
      omega
    have haS : a ∈ S := by
      rw [h.nbr,mem_near] at ha
      exact ha.1
    obtain ⟨s,hs,t,ht,st⟩ := Finset.one_lt_card.mp two
    rw [mem_near] at hs ht
    rcases link s hs.1 t ht.1 st with e | ⟨m,hm,sm,mt⟩
    · exact h.free a haS s (h.sub hs.1) t (h.sub ht.1) hs.2 e ht.2
    have := sq a s m t haS (h.sub hs.1) (h.sub hm) (h.sub ht.1)
      (fun e => h.hNT a ha (e ▸ hm)) st hs.2 sm mt ht.2.symm
    omega
  have q3p2 : q3 ≠ p2 := by
    rintro rfl
    rcases only2 q2 k2 f23.symm with e | e
    · exact q2p1 e
    · exact e32 e.symm
  have p3p0 : p3 ≠ p0 := by
    rintro rfl
    rcases only0 p2 h2 e23.symm with e | e
    · exact b3 e.symm
    · exact p2q1 e
  have q3p0 : q3 ≠ p0 := by
    rintro rfl
    rcases only0 q2 k2 f23.symm with e | e
    · exact q2p1 e
    · exact b4 e.symm
  have p3q1 : p3 ≠ q1 := by
    rintro rfl
    rcases onlyq1 p2 h2 e23.symm with e | e
    · exact p2p0 e
    · exact e22 e
  have q3p1 : q3 ≠ p1 := by
    rintro rfl
    rcases only1 q2 k2 f23.symm with e | e
    · exact q2p0 e
    · exact e22 e.symm
  by_cases e33 : p3 = q3
  · subst e33
    obtain ⟨y,hy,yp2,e3y,only3⟩ := next h3 h2 e23.symm
    have hyq : q2 = y := (only3 q2 k2 f23.symm).resolve_left (Ne.symm e22)
    subst hyq
    have full := h.conn {p0,p1,q1,p2,q2,p3} ⟨by
      intro u hu
      simp only [Finset.mem_insert,Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption,by
      intro u hu w hw e
      simp only [Finset.mem_insert,Finset.mem_singleton] at hu ⊢
      rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
      · have := only0 w hw e; tauto
      · have := only1 w hw e; tauto
      · have := onlyq1 w hw e; tauto
      · have := only2 w hw e; tauto
      · have := onlyq2 w hw e; tauto
      · have := only3 w hw e; tauto⟩ ⟨p0,by simp⟩
    refine paint (fun u => u = p0 ∨ u = p2 ∨ u = q2) fun u hu w hw e => ?_
    rw [← full] at hu
    simp only [Finset.mem_insert,Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
    · rcases only0 w hw e with rfl | rfl <;> grind
    · rcases only1 w hw e with rfl | rfl <;> grind
    · rcases onlyq1 w hw e with rfl | rfl <;> grind
    · rcases only2 w hw e with rfl | rfl <;> grind
    · rcases onlyq2 w hw e with rfl | rfl <;> grind
    · rcases only3 w hw e with rfl | rfl <;> grind
  have seven : ({p0,p1,q1,p2,q2,p3,q3} : Finset V).card = 7 := by
    rw [Finset.card_insert_of_notMem (by simp; grind),
      Finset.card_insert_of_notMem (by simp; grind),
      Finset.card_insert_of_notMem (by simp; grind),
      Finset.card_insert_of_notMem (by simp; grind),
      Finset.card_insert_of_notMem (by simp; grind),
      Finset.card_insert_of_notMem (by simp; grind),Finset.card_singleton]
  have : ({p0,p1,q1,p2,q2,p3,q3} : Finset V) ⊆ T := by
    intro u hu
    simp only [Finset.mem_insert,Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have := Finset.card_le_card this
  omega

end RateCut.Cert.Subcubic
