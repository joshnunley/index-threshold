import Programs.Sparse

/-! Triangle-free graphs of maximum degree three have fractional chromatic number below three.
    The proof colors a vertex z of the obstruction with zero, where z has a marked neighbor and
    leaves a part as large as possible. -/

namespace RateCut.Cert.Subcubic
open scoped Classical

variable {V : Type} {X : SimpleGraph V} {S T C M K N : Finset V} {u v w x y z a b : V}

theorem Rest.false (h : Rest X S N T M v) : False := by
  obtain ⟨z₀,hz₀,hzM₀⟩ := h.plain
  have tri {a b c : V} (ha : a ∈ T) (hb : b ∈ T) (hc : c ∈ T) :=
    h.free a (h.sub ha) b (h.sub hb) c (h.sub hc)
  let B : V → Prop := fun z => z ∈ T ∧ z ∉ M ∧ ∃ w ∈ T, w ∈ M ∧ X.Adj z w
  obtain ⟨z₁,w₁,hB₁,hw₁⟩ : ∃ z w, B z ∧ w ∈ T ∧ w ∈ M ∧ X.Adj z w := by
    by_contra hn
    have := h.conn (T.filter (· ∈ M)) ⟨Finset.filter_subset _ _,fun u hu w hw e => by
      rw [Finset.mem_filter] at hu ⊢
      refine ⟨hw,?_⟩
      by_contra hm
      exact hn ⟨w,u,⟨hw,hm,u,hu.1,hu.2,e.symm⟩,hu.1,hu.2,e.symm⟩⟩
      (by rw [← Finset.card_pos]; have := h.four; omega)
    rw [← this,Finset.mem_filter] at hz₀
    exact hzM₀ hz₀.2
  obtain ⟨⟨z,y⟩,hzy,most⟩ := Finset.exists_max_image
    ((T ×ˢ T).filter fun p => B p.1 ∧ p.2 ≠ p.1) (fun p => (part X (T.erase p.1) p.2).card)
    ⟨(z₁,w₁),by
      simp only [Finset.mem_filter,Finset.mem_product]
      exact ⟨⟨hB₁.1,hw₁.1⟩,hB₁,hw₁.2.2.ne'⟩⟩
  simp only [Finset.mem_filter,Finset.mem_product] at hzy
  obtain ⟨⟨hz,hyT⟩,hB,hyz⟩ := hzy
  have hzM : z ∉ M := hB.2.1
  set E := T.erase z with hE
  have memE {u : V} : u ∈ E ↔ u ≠ z ∧ u ∈ T := Finset.mem_erase
  have hy : y ∈ E := memE.mpr ⟨hyz,hyT⟩
  set D := part X E y with hD
  have hDc : Closed X E D := part_closed
  -- every part of the rest touches z
  have touch {C : Finset V} (hC : Closed X E C) (hn : C.Nonempty) : ∃ u ∈ C, X.Adj z u := by
    by_contra hc
    push Not at hc
    have := h.conn C ⟨fun u hu => (memE.mp (hC.1 hu)).2,fun u hu w hw e =>
      hC.2 u hu w (memE.mpr ⟨fun hwz => hc u hu (hwz ▸ e.symm),hw⟩) e⟩ hn
    rw [← this] at hz
    exact (memE.mp (hC.1 hz)).1 rfl
  -- the other parts contain no candidate for z
  have away {x z' : V} (hx : x ∈ E) (hne : part X E x ≠ D) (hz' : z' ∈ part X E x) : ¬ B z' := by
    intro hB'
    have hz'E := (part_closed (X:=X) (S:=E) (x:=x)).1 hz'
    have hz'D : z' ∉ D := fun hd => hne ((part_eq hx hz').symm.trans (part_eq hy hd))
    have hzz : z ≠ z' := (memE.mp hz'E).1.symm
    have hzE' : z ∈ T.erase z' := Finset.mem_erase.mpr ⟨hzz,hz⟩
    have hP := part_closed (X:=X) (S:=T.erase z') (x:=z)
    set P := part X (T.erase z') z with hPd
    obtain ⟨u,hu,e⟩ := touch hDc ⟨y,mem_part hy⟩
    have inP : u ∈ P := hP.2 z (mem_part hzE') u
      (Finset.mem_erase.mpr ⟨fun h' => hz'D (h' ▸ hu),(memE.mp (hDc.1 hu)).2⟩) e
    have sub : D.filter (· ∈ P) = D := part_connected hy ⟨Finset.filter_subset _ _,by
      intro p hp q hq e
      rw [Finset.mem_filter] at hp ⊢
      exact ⟨hq,hP.2 p hp.2 q (Finset.mem_erase.mpr ⟨fun h' => hz'D (h' ▸ hq),
        (memE.mp (hDc.1 hq)).2⟩) e⟩⟩ ⟨u,Finset.mem_filter.mpr ⟨hu,inP⟩⟩
    have lt : D.card < P.card := by
      apply Finset.card_lt_card
      refine ⟨fun p hp => ?_,fun hs => ?_⟩
      · rw [← sub,Finset.mem_filter] at hp
        exact hp.2
      · exact (memE.mp (hDc.1 (hs (mem_part hzE')))).1 rfl
    have := most (z',z) (by
      simp only [Finset.mem_filter,Finset.mem_product]
      exact ⟨⟨hB'.1,hz⟩,hB',hzz⟩)
    change P.card ≤ D.card at this
    omega
  -- the other parts are all marked or all unmarked
  have pure {x : V} (hx : x ∈ E) (hne : part X E x ≠ D) :
      (∀ u ∈ part X E x, u ∈ M) ∨ ∀ u ∈ part X E x, u ∉ M := by
    have hP := part_closed (X:=X) (S:=E) (x:=x)
    by_cases hn : ((part X E x).filter (· ∈ M)).Nonempty
    · left
      have := part_connected hx (C:=(part X E x).filter (· ∈ M)) ⟨Finset.filter_subset _ _,by
        intro u hu w hw e
        rw [Finset.mem_filter] at hu ⊢
        refine ⟨hw,?_⟩
        by_contra hm
        exact away hx hne hw ⟨(memE.mp (hP.1 hw)).2,hm,u,(memE.mp (hP.1 hu.1)).2,hu.2,e.symm⟩⟩ hn
      intro u hu
      rw [← this,Finset.mem_filter] at hu
      exact hu.2
    right
    intro u hu hm
    exact hn ⟨u,Finset.mem_filter.mpr ⟨hu,hm⟩⟩
  set M' := T.filter fun u => u ∈ M ∨ X.Adj z u with hM'
  have markM {u : V} (hu : u ∈ T) : u ∈ M' ↔ u ∈ M ∨ X.Adj z u := by simp [hM',hu]
  have badE : ¬ Good X E M' := by
    rintro ⟨c,hc,hm⟩
    refine h.bad ⟨fun u => if u = z then 0 else c u,fun u hu w hw e => ?_,fun u hu hum => ?_⟩
    · dsimp only
      split_ifs with p q q
      · exact absurd (p.trans q.symm) e.ne
      · exact (hm w (memE.mpr ⟨q,hw⟩) ((markM hw).mpr (.inr (p ▸ e)))).symm
      · exact hm u (memE.mpr ⟨p,hu⟩) ((markM hu).mpr (.inr (q ▸ e.symm)))
      · exact hc u (memE.mpr ⟨p,hu⟩) w (memE.mpr ⟨q,hw⟩) e
    have p : u ≠ z := fun e => hzM (e ▸ hum)
    dsimp only
    rw [ite_eq_right p]
    exact hm u (memE.mpr ⟨p,hu⟩) ((markM hu).mpr (.inl hum))
  have loss {u : V} (hu : u ∈ T) (e : X.Adj z u) : (near X E u).card + 1 = (near X T u).card := by
    have : near X E u = (near X T u).erase z := by
      ext w
      simp only [mem_near,memE,Finset.mem_erase]
      tauto
    have hz' : z ∈ near X T u := mem_near.mpr ⟨hz,e.symm⟩
    rw [this,Finset.card_erase_of_mem hz']
    have := Finset.card_pos.mpr ⟨z,hz'⟩
    omega
  obtain ⟨x,hx,badK,tight⟩ := stuck badE (by
    intro u hu
    have huT := (memE.mp hu).2
    have ht := h.tight u huT
    by_cases e : X.Adj z u
    · rw [mark_mem ((markM huT).mpr (.inr e))]
      have := loss huT e
      omega
    have : (near X E u).card ≤ (near X T u).card :=
      Finset.card_le_card (near_mono (Finset.erase_subset _ _))
    have : mark M' u = mark M u := by
      by_cases hm : u ∈ M
      · rw [mark_mem hm,mark_mem ((markM huT).mpr (.inl hm))]
      · rw [mark_not hm,mark_not (fun h' => ((markM huT).mp h').elim hm e)]
    omega)
  have hK := part_closed (X:=X) (S:=E) (x:=x)
  have inT {u : V} (hu : u ∈ part X E x) : u ∈ T := (memE.mp (hK.1 hu)).2
  have room {u : V} (hu : u ∈ part X E x) (hm : u ∈ M) : ¬ X.Adj z u := by
    intro e
    have h1 := tight u hu
    have h2 := h.pair (inT hu) hm
    have h3 := loss (inT hu) e
    rw [mark_mem ((markM (inT hu)).mpr (.inl hm))] at h1
    omega
  have degz : (near X T z).card = 3 := by
    have := h.tight z hz
    rw [mark_not hzM] at this
    omega
  have hvE : v ∉ part X E x := fun hv => h.hvT (inT hv)
  have capK : ∀ u ∈ part X E x, (near X (part X E x) u).card + mark M' u ≤ 3 := fun u hu => by
    rw [near_closed hK hu]
    exact (tight u hu).le
  have freeK : Sparse X (part X E x) := h.free.mono fun u hu => h.sub (inT hu)
  by_cases same : part X E x = D
  · rw [same] at inT room capK freeK hvE badK
    obtain ⟨-,-,w,hw,hwM,zw⟩ := hB
    have hwE : w ∈ E := memE.mpr ⟨zw.ne',hw⟩
    have hQ := part_closed (X:=X) (S:=E) (x:=w)
    have hne : part X E w ≠ D := fun e => room (e ▸ mem_part hwE) hwM zw
    have hwQ : w ∈ part X E w := mem_part hwE
    set Q := part X E w with hQd
    have allQ : ∀ u ∈ Q, u ∈ M := (pure hwE hne).resolve_right fun hn => hn w hwQ hwM
    have QT {u : V} (hu : u ∈ Q) : u ∈ T := (memE.mp (hQ.1 hu)).2
    have QD {u : V} (hu : u ∈ Q) : u ∉ D := fun hd =>
      hne ((part_eq hwE hu).symm.trans (part_eq hy hd))
    have step {u s : V} (hu : u ∈ Q) (hs : s ∈ T) (e : X.Adj u s) (sz : s ≠ z) : s ∈ Q :=
      hQ.2 u hu s (memE.mpr ⟨sz,hs⟩) e
    have next {u s : V} (hu : u ∈ Q) (hs : s ∈ T) (e : X.Adj u s) :=
      other (h.pair (QT hu) (allQ u hu)) (mem_near.mpr ⟨hs,e⟩)
    have four : 4 ≤ (D.filter (· ∈ M')).card := by
      by_contra hn
      exact badK (few hvE capK freeK (by omega))
    -- marks of D, counted by the marks and the neighbors of z that lie in Q
    have count (F G : Finset V) (hF : F ⊆ Q) (hG : G ⊆ Q) (hGz : ∀ u ∈ G, X.Adj z u) :
        (D.filter (· ∈ M')).card + F.card + G.card ≤ (T.filter (· ∈ M)).card + 3 := by
      have sub : D.filter (· ∈ M') ⊆ (T.filter (· ∈ M) \ F) ∪ (near X T z \ G) := by
        intro u hu
        rw [Finset.mem_filter] at hu
        have huT := inT hu.1
        rw [Finset.mem_union,Finset.mem_sdiff,Finset.mem_sdiff,Finset.mem_filter,mem_near]
        rcases (markM huT).mp hu.2 with e | e
        · exact .inl ⟨⟨huT,e⟩,fun hf => QD (hF hf) hu.1⟩
        · exact .inr ⟨⟨huT,e⟩,fun hg => QD (hG hg) hu.1⟩
      have h1 := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
      have h2 := Finset.card_sdiff_add_card_eq_card (s:=F) (t:=T.filter (· ∈ M)) fun u hu =>
        Finset.mem_filter.mpr ⟨QT (hF hu),allQ u (hF hu)⟩
      have h3 := Finset.card_sdiff_add_card_eq_card (s:=G) (t:=near X T z) fun u hu =>
        mem_near.mpr ⟨QT (hG hu),hGz u hu⟩
      omega
    obtain ⟨p1,h1,p1z,e1,only⟩ := next hwQ hz zw.symm
    have k1 := step hwQ h1 e1 p1z
    obtain ⟨p2,h2,p2w,e2,only1⟩ := next k1 hw e1.symm
    have p2z : p2 ≠ z := fun e => tri hz hw h1 zw e1 (e ▸ e2).symm
    have k2 := step k1 h2 e2 p2z
    obtain ⟨p3,h3,p3p1,e3,only2⟩ := next k2 h1 e2.symm
    by_cases p3z : p3 = z
    · subst p3z
      have sq := h.square (h.sub hz) (h.sub hw) (h.sub h1) (h.sub h2) p1z.symm p2w.symm
        zw e1 e2 e3
      have := count {w,p1,p2} {w,p2} (by
        intro u hu
        simp only [Finset.mem_insert,Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl <;> assumption) (by
        intro u hu
        simp only [Finset.mem_insert,Finset.mem_singleton] at hu
        rcases hu with rfl | rfl <;> assumption) (by
        intro u hu
        simp only [Finset.mem_insert,Finset.mem_singleton] at hu
        rcases hu with rfl | rfl
        exacts [zw,e3.symm])
      rw [Finset.card_insert_of_notMem (by simp [e1.ne,p2w.symm]),Finset.card_pair e2.ne,
        Finset.card_pair p2w.symm] at this
      omega
    have k3 := step k2 h3 e3 p3z
    have p3w : p3 ≠ w := fun e => tri hw h1 h2 e1 e2 (e ▸ e3).symm
    obtain ⟨p4,h4,p4p2,e4,only3⟩ := next k3 h2 e3.symm
    have six := h.six
    have c4 : ({w,p1,p2,p3} : Finset V).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [e1.ne,p2w.symm,p3w.symm]),
        Finset.card_insert_of_notMem (by simp [e2.ne,p3p1.symm]),Finset.card_pair e3.ne]
    by_cases p4z : p4 = z
    · subst p4z
      have := count {w,p1,p2,p3} {w,p3} (by
        intro u hu
        simp only [Finset.mem_insert,Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl | rfl <;> assumption) (by
        intro u hu
        simp only [Finset.mem_insert,Finset.mem_singleton] at hu
        rcases hu with rfl | rfl <;> assumption) (by
        intro u hu
        simp only [Finset.mem_insert,Finset.mem_singleton] at hu
        rcases hu with rfl | rfl
        exacts [zw,e4.symm])
      rw [c4,Finset.card_pair p3w.symm] at this
      omega
    have k4 := step k3 h4 e4 p4z
    have p4w : p4 ≠ w := by
      rintro rfl
      rcases only p3 h3 e4.symm with e | e
      · exact p3z e
      · exact p3p1 e
    have p4p1 : p4 ≠ p1 := by
      rintro rfl
      rcases only1 p3 h3 e4.symm with e | e
      · exact p3w e
      · exact e3.ne e.symm
    have := count {p4,w,p1,p2,p3} {w} (by
      intro u hu
      simp only [Finset.mem_insert,Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl | rfl <;> assumption) (by simpa using hwQ) (by
      intro u hu
      rw [Finset.mem_singleton] at hu
      exact hu ▸ zw)
    rw [Finset.card_insert_of_notMem (by simp [p4w,p4p1,p4p2,e4.ne']),c4,
      Finset.card_singleton] at this
    omega
  rcases pure hx same with all | all
  · obtain ⟨u,hu,e⟩ := touch hK ⟨x,mem_part hx⟩
    exact room hu (all u hu) e
  refine badK (few hvE capK freeK ((Finset.card_le_card fun u hu => ?_).trans degz.le))
  rw [Finset.mem_filter] at hu
  exact mem_near.mpr ⟨inT hu.1,((markM (inT hu.1)).mp hu.2).resolve_left (all u hu.1)⟩

/-- Deleting a well-chosen vertex leaves a coloring that is zero on all of its neighbors. -/
theorem rich (hn : S.Nonempty) (cubic : ∀ u ∈ S, (near X S u).card ≤ 3) (free : Sparse X S) :
    ∃ v ∈ S, ∃ c : V → Fin 3, Proper X (S.erase v) c ∧ ∀ a ∈ near X S v, c a = 0 := by
  obtain ⟨v,hv,choice⟩ : ∃ v ∈ S, (∃ a ∈ near X S v, ∃ b ∈ near X S v, ∃ u ∈ S,
      a ≠ b ∧ u ≠ v ∧ X.Adj a u ∧ X.Adj u b) ∨
    ∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, ∀ s ∈ S, p ≠ r → q ≠ s →
      X.Adj p q → X.Adj q r → X.Adj r s → ¬ X.Adj s p := by
    by_cases h : ∃ v ∈ S, ∃ a ∈ near X S v, ∃ b ∈ near X S v, ∃ u ∈ S,
      a ≠ b ∧ u ≠ v ∧ X.Adj a u ∧ X.Adj u b
    · obtain ⟨v,hv,h⟩ := h
      exact ⟨v,hv,.inl h⟩
    obtain ⟨v,hv⟩ := hn
    refine ⟨v,hv,.inr fun p hp q hq r hr s hs pr qs pq qr rs sp => h ?_⟩
    exact ⟨p,hp,q,mem_near.mpr ⟨hq,pq⟩,s,mem_near.mpr ⟨hs,sp.symm⟩,r,hr,qs,pr.symm,qr,rs⟩
  refine ⟨v,hv,?_⟩
  set N := near X S v with hN
  set W := (S \ N).erase v with hW
  set M := S.filter fun u => ∃ a ∈ N, X.Adj u a with hM
  have memW {u : V} : u ∈ W ↔ u ≠ v ∧ u ∈ S ∧ u ∉ N := by simp [hW]
  have markM {u : V} (hu : u ∈ S) : u ∈ M ↔ ∃ a ∈ N, X.Adj u a := by simp [hM,hu]
  have WS : W ⊆ S := fun u hu => (memW.mp hu).2.1
  have good : Good X W M := by
    by_contra bad
    have drop {u : V} (hu : u ∈ W) (F : Finset V) (hF : F ⊆ N) (e : ∀ a ∈ F, X.Adj u a) :
        (near X W u).card + F.card ≤ 3 := by
      have : Disjoint (near X W u) F := by
        rw [Finset.disjoint_left]
        exact fun a ha hf => (memW.mp (mem_near.mp ha).1).2.2 (hF hf)
      rw [← Finset.card_union_of_disjoint this]
      refine le_trans (Finset.card_le_card ?_) (cubic u (WS hu))
      intro a ha
      rcases Finset.mem_union.mp ha with ha | ha
      · exact near_mono WS ha
      · exact mem_near.mpr ⟨(mem_near.mp (hF ha)).1,e a ha⟩
    obtain ⟨x,hx,badT,tight⟩ := stuck bad (by
      intro u hu
      by_cases hm : u ∈ M
      · obtain ⟨a,ha,e⟩ := (markM (WS hu)).mp hm
        rw [mark_mem hm]
        simpa using drop hu {a} (by simpa using ha) (by simpa using e)
      · rw [mark_not hm]
        simpa using drop hu ∅ (by simp) (by simp))
    have hT := part_closed (X:=X) (S:=W) (x:=x)
    exact Rest.false (X:=X) (S:=S) (N:=N) (T:=part X W x) (M:=M) (v:=v) {
      cubic := cubic
      free := free
      hv := hv
      nbr := hN
      sub := hT.1.trans WS
      hvT := fun h => (memW.mp (hT.1 h)).1 rfl
      hNT := fun a ha h => (memW.mp (hT.1 h)).2.2 ha
      marks := fun u hu => markM (WS (hT.1 hu))
      conn := fun C hC hn => part_connected hx hC hn
      some := ⟨x,mem_part hx⟩
      tight := fun u hu => by
        rw [near_closed hT hu]
        exact tight u hu
      bad := badT
      once := fun u hu a ha b hb ua ub => by
        by_contra ab
        have h1 := drop (hT.1 hu) {a,b} (by
          intro s hs
          simp only [Finset.mem_insert,Finset.mem_singleton] at hs
          rcases hs with rfl | rfl <;> assumption) (by
          intro s hs
          simp only [Finset.mem_insert,Finset.mem_singleton] at hs
          rcases hs with rfl | rfl <;> assumption)
        have h2 := tight u hu
        rw [mark_mem ((markM (WS (hT.1 hu))).mpr ⟨a,ha,ua⟩)] at h2
        rw [Finset.card_pair ab] at h1
        omega
      choice := choice }
  obtain ⟨c,hc,hm⟩ := good
  refine ⟨fun u => if u ∈ N then 0 else c u,fun u hu w hw e => ?_,fun a ha => by simp [ha]⟩
  rw [Finset.mem_erase] at hu hw
  dsimp only
  split_ifs with p q q
  · exact absurd (mem_near.mp q).2 (free v hv u hu.2 w hw.2 (mem_near.mp p).2 e)
  · exact (hm w (memW.mpr ⟨hw.1,hw.2,q⟩) ((markM hw.2).mpr ⟨u,p,e.symm⟩)).symm
  · exact hm u (memW.mpr ⟨hu.1,hu.2,p⟩) ((markM hu.2).mpr ⟨w,q,e⟩)
  · exact hc u (memW.mpr ⟨hu.1,hu.2,p⟩) w (memW.mpr ⟨hw.1,hw.2,q⟩) e

/-- A fractional coloring with fewer than three times as many colors as each vertex has. -/
theorem below_three (n : ℕ) : ∀ S : Finset V, S.card = n →
    (∀ u ∈ S, (near X S u).card ≤ 3) → Sparse X S →
    ∃ (I : Type) (_ : Fintype I) (w : ℕ), 0 < w ∧ Fintype.card I < 3*w ∧
      ∃ s : V → Finset I, (∀ u ∈ S, w ≤ (s u).card) ∧
        ∀ u ∈ S, ∀ v ∈ S, X.Adj u v → Disjoint (s u) (s v) := by
  induction n with
  | zero =>
    intro S h _ _
    rw [Finset.card_eq_zero] at h
    subst h
    exact ⟨Empty,inferInstance,1,by simp,by simp,fun _ => ∅,by simp,by simp⟩
  | succ n ih =>
    intro S hS cubic free
    obtain ⟨v,hv,c,hc,zero⟩ := rich (by rw [← Finset.card_pos]; omega) cubic free
    have sub : S.erase v ⊆ S := Finset.erase_subset _ _
    obtain ⟨I,_,w,hw,hI,s,big,apart⟩ := ih (S.erase v)
      (by rw [Finset.card_erase_of_mem hv,hS]; rfl)
      (fun u hu => (Finset.card_le_card (near_mono sub)).trans (cubic u (sub hu)))
      (free.mono sub)
    refine ⟨(Fin w × Fin 3) ⊕ I,inferInstance,2*w,by omega,?_,
      fun u => if u = v then Finset.disjSum (Finset.univ ×ˢ {1,2}) ∅ else
        Finset.disjSum (Finset.univ ×ˢ {c u}) (s u),fun u hu => ?_,?_⟩
    · simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
      omega
    · dsimp only
      split_ifs with p
      · rw [Finset.card_disjSum,Finset.card_product]
        simp
        omega
      · have := big u (Finset.mem_erase.mpr ⟨p,hu⟩)
        rw [Finset.card_disjSum,Finset.card_product]
        simp
        omega
    have cross {a : V} (ha : a ∈ S) (e : X.Adj v a) :
        Disjoint (Finset.disjSum ((Finset.univ : Finset (Fin w)) ×ˢ {1,2}) (∅ : Finset I))
          (Finset.disjSum (Finset.univ ×ˢ {c a}) (s a)) := by
      rw [zero a (mem_near.mpr ⟨ha,e⟩),Finset.disjoint_left]
      rintro (⟨i,j⟩ | i) h1 h2
      · simp at h1 h2
        subst h2
        simp at h1
      · simp at h1
    intro u hu t ht e
    dsimp only
    split_ifs with p q q
    · exact absurd (p.trans q.symm) e.ne
    · subst p
      exact cross ht e
    · subst q
      exact (cross hu e.symm).symm
    have hu' : u ∈ S.erase v := Finset.mem_erase.mpr ⟨p,hu⟩
    have ht' : t ∈ S.erase v := Finset.mem_erase.mpr ⟨q,ht⟩
    rw [Finset.disjoint_left]
    rintro (⟨i,j⟩ | i) h1 h2
    · simp at h1 h2
      exact hc u hu' t ht' e (h1.trans h2.symm)
    · simp at h1 h2
      exact Finset.disjoint_left.mp (apart u hu' t ht' e) h1 h2

end RateCut.Cert.Subcubic
