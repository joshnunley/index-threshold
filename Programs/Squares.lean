import Programs.Tees

/-! The square relations and the marked pair, and the summary for a diagram of rate six. -/

namespace RateCut.Force.Rules
open Finset Source Mark Space
open scoped Classical
noncomputable section

variable {L P Q : Type} [Fintype L] [Fintype P] {D : Diagram L P Q}
  {X : Space} {ι : Mark L P → ℕ} (h : Rules X D ι) {A : Finset ℕ}
  {U : Fin 4 → ℕ} (hU : ∀ i, Joint X D ι i (U i))

omit [Fintype L] [Fintype P] in
lemma touches_iff {s : P} {i j k : Node} (e : Joins (D.a s) (D.b s) i j) :
    D.touches k s ↔ k = i ∨ k = j := by
  unfold Diagram.touches
  rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact or_congr eq_comm eq_comm
  exact (or_congr eq_comm eq_comm).trans or_comm

variable (ι) in
/-- The four outputs. -/
def outputs : Finset ℕ := univ.image fun i => ι (out i)

omit [Fintype L] [Fintype P] in
lemma mem_outputs (i : Node) : ι (out i) ∈ outputs ι := mem_image_of_mem _ (mem_univ i)

omit [Fintype L] [Fintype P] in
lemma on_all {S : Finset P} (hS : ∀ s ∈ S, X.Cl A (ι (mask s))) : ∀ a ∈ on ι S, X.Cl A a := by
  intro a ha
  obtain ⟨c,hc,rfl⟩ := mem_image.mp ha
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hc
  exact hS t ht

omit [Fintype L] [Fintype P] in
lemma outputs_all (hS : ∀ i, X.Cl A (ι (out i))) : ∀ a ∈ outputs ι, X.Cl A a := by
  intro a ha
  obtain ⟨i,-,rfl⟩ := mem_image.mp ha
  exact hS i

/-- The other ports at the two ends of a port. -/
def inc (D : Diagram L P Q) (s : P) : Finset P :=
  univ.filter fun t => t ≠ s ∧ (D.touches (D.a s) t ∨ D.touches (D.b s) t)

include h

lemma outputs_le : X.F (outputs ι) ≤ 4 := by
  have (S : Finset Node) : X.F (S.image fun i => ι (out i)) ≤ #S := by
    induction S using Finset.induction_on with
    | empty => simp [X.empty]
    | @insert i S hi ih =>
      rw [image_insert,card_insert_of_notMem hi]
      push_cast
      linarith [X.add_one (ι (out i)) (S.image fun i => ι (out i)),h.unit (out i)]
  exact (this univ).trans (by simp)

include hU
variable {s : P} {τ : ℕ}

omit h in
lemma tee_data (t : Tee X D ι U s τ) : X.Cl (at' ι data) τ :=
  t.edge.pt (joint_data hU _) (joint_data hU _)

/-- Masks at other nodes are not needed to find the edge of a port. -/
lemma tee_local (t : Tee X D ι U s τ) :
    X.Cl ({ι (out (D.a s)),ι (out (D.b s))} ∪ on ι (inc D s)) τ := by
  set G := {ι (out (D.a s)),ι (out (D.b s))} ∪ on ι (inc D s) with hG
  let N : Finset P := univ.filter fun t => ¬ (D.touches (D.a s) t ∨ D.touches (D.b s) t)
  let S : Finset (Base L P) := data ∪ (insert s (inc D s)).image .inr
  have hd : Disjoint S (N.image .inr) := by
    rw [disjoint_left]
    intro b hb hn
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hn
    simp only [S,mem_union,mem_data,mem_image,mem_insert,Sum.inr.injEq,exists_eq_right,inc,
      mem_filter,mem_univ,true_and,reduceCtorEq,exists_false,false_or] at hb
    apply (mem_filter.mp ht).2
    rcases hb with rfl|hb
    · exact .inl (.inl rfl)
    exact hb.2
  have hdS (i : Node) (k : L) : X.Cl (at' ι S) (ι (datum i k)) :=
    cl_datum subset_rfl (by simp [S])
  have hmS (t : P) (ht : D.touches (D.a s) t ∨ D.touches (D.b s) t) :
      X.Cl (at' ι S) (ι (mask t)) :=
    cl_mask subset_rfl (by
      by_cases e : t = s <;> simp [S,inc,e,ht])
  have m := h.indep (J:=insert τ G) hd (by
    intro b hb
    simp only [hG,mem_union,mem_insert,mem_singleton] at hb
    rcases hb with rfl|(rfl|rfl)|hb
    · exact (tee_data hU t).mono (image_subset_image subset_union_left)
    · exact h.row_out _ (hdS _) fun t ht => hmS t (.inl ht)
    · exact h.row_out _ (hdS _) fun t ht => hmS t (.inr ht)
    exact on_all (fun t ht => hmS t (mem_filter.mp ht).2.2) b hb)
  have r1 : mu X ι (N.image .inr) = #N := h.on_rank N
  have r2 : X.F (insert τ G ∪ on ι N) ≤ X.F (G ∪ on ι N) := by
    rw [insert_union]
    refine t.outs.mono ?_
    intro b hb
    rcases mem_union.mp hb with hb|hb
    · exact mem_union_left _ (mem_union_left _ hb)
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hb
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hc
    by_cases e : D.touches (D.a s) t ∨ D.touches (D.b s) t
    · exact mem_union_left _ (mem_union_right _ (mem_image_of_mem _ (mem_image_of_mem _
        (mem_filter.mpr ⟨mem_univ t,(mem_erase.mp ht).1,e⟩))))
    exact mem_union_right _ (mem_image_of_mem _ (mem_image_of_mem _
        (mem_filter.mpr ⟨mem_univ t,e⟩)))
  have r3 := X.join G (on ι N)
  have r4 := h.on_rank N
  have r5 : X.F (insert τ G ∪ at' ι (N.image .inr)) = X.F (insert τ G ∪ on ι N) := rfl
  unfold Cl
  linarith

/-- Two ports with disjoint ends. -/
lemma matching {p r : P} {τp τr : ℕ} (hp : Tee X D ι U p τp) (hr : Tee X D ι U r τr)
    (dis : ∀ i, D.touches i p → ¬ D.touches i r) (S : Finset P) (hpS : p ∉ S) (hrS : r ∉ S) :
    X.F ({τp,τr} ∪ (outputs ι ∪ on ι S)) + mu X ι data ≤
      X.F (at' ι data ∪ (outputs ι ∪ on ι S)) + 2 := by
  have hpr : p ≠ r := by
    rintro rfl
    exact dis _ (.inl rfl) (.inl rfl)
  let M : Finset P := (univ.erase p).erase r
  have hM {t : P} (h1 : t ≠ p) (h2 : t ≠ r) : t ∈ M := by simp [M,h1,h2]
  have cM : (#M:ℝ) = #(univ : Finset P) - 2 := by
    have h1 : #M + 2 = #(univ : Finset P) := by
      unfold M
      have h1 := card_erase_add_one (mem_univ p)
      have h2 := card_erase_add_one (show r ∈ univ.erase p by simp [hpr.symm])
      omega
    rw [← h1]
    push_cast
    ring
  have loc {s : P} {τ : ℕ} (t : Tee X D ι U s τ) (hi : ∀ t ∈ inc D s, t ∈ M) :
      X.Cl (outputs ι ∪ on ι M) τ := by
    refine (h.tee_local hU t).mono (union_subset_union ?_ ?_)
    · intro b hb
      simp only [mem_insert,mem_singleton] at hb
      rcases hb with rfl|rfl <;> exact mem_outputs _
    exact image_subset_image (image_subset_image hi)
  have m := meet (X:=X) (A:=at' ι data ∪ (outputs ι ∪ on ι S)) (B:=outputs ι ∪ on ι M)
    (T:={τp,τr} ∪ (outputs ι ∪ on ι S)) (U:=at' ι data ∪ on ι univ) (by
      intro b hb
      rcases mem_union.mp hb with hb|hb
      · simp only [mem_insert,mem_singleton] at hb
        rcases hb with rfl|rfl
        · exact (tee_data hU hp).mono subset_union_left
        exact (tee_data hU hr).mono subset_union_left
      exact Cl.mem (mem_union_right _ hb)) (by
      intro b hb
      rcases mem_union.mp hb with hb|hb
      · simp only [mem_insert,mem_singleton] at hb
        rcases hb with rfl|rfl
        · refine loc hp fun t ht => ?_
          obtain ⟨-,hn,ht⟩ := mem_filter.mp ht
          refine hM hn ?_
          rintro rfl
          rcases ht with ht|ht
          · exact dis _ (.inl rfl) ht
          exact dis _ (.inr rfl) ht
        refine loc hr fun t ht => ?_
        obtain ⟨-,hn,ht⟩ := mem_filter.mp ht
        refine hM ?_ hn
        rintro rfl
        rcases ht with ht|ht
        · exact dis _ ht (.inl rfl)
        exact dis _ ht (.inr rfl)
      rcases mem_union.mp hb with hb|hb
      · exact Cl.mem (mem_union_left _ hb)
      refine on_all (fun t ht => on_cl subset_union_right (hM ?_ ?_)) b hb
      · rintro rfl; exact hpS ht
      rintro rfl; exact hrS ht) (by
      have hd (i : Node) (k : L) : X.Cl (at' ι data ∪ (outputs ι ∪ on ι S) ∪ (outputs ι ∪ on ι M))
          (ι (datum i k)) :=
        cl_datum (subset_union_left.trans subset_union_left) (by simp)
      have ho (i : Node) : X.Cl (at' ι data ∪ (outputs ι ∪ on ι S) ∪ (outputs ι ∪ on ι M))
          (ι (out i)) :=
        Cl.mem (mem_union_right _ (mem_union_left _ (mem_outputs i)))
      have hm {t : P} (ht : t ∈ M) :
          X.Cl (at' ι data ∪ (outputs ι ∪ on ι S) ∪ (outputs ι ∪ on ι M)) (ι (mask t)) :=
        on_cl (subset_union_right.trans subset_union_right) ht
      have hmp := h.row_mask (D.a p) p (.inl rfl) (hd _) (fun t ht hn => hm (hM hn (by
        rintro rfl; exact dis _ (.inl rfl) ht))) (ho _)
      have hmr := h.row_mask (D.a r) r (.inl rfl) (hd _) (fun t ht hn => hm (hM (by
        rintro rfl; exact dis _ ht (.inl rfl)) hn)) (ho _)
      intro b hb
      rcases mem_union.mp hb with hb|hb
      · exact Cl.mem (mem_union_left _ (mem_union_left _ hb))
      refine on_all (fun t _ => ?_) b hb
      by_cases e1 : t = p
      · exact e1 ▸ hmp
      by_cases e2 : t = r
      · exact e2 ▸ hmr
      exact hm (hM e1 e2))
  have r1 := h.full_rank (A:=at' ι data ∪ on ι univ) (S:=univ)
    (fun j k => cl_datum subset_union_left (by simp))
    (fun t _ => on_cl subset_union_right (mem_univ t))
  have r2 := X.join (outputs ι) (on ι M)
  have r3 := h.on_rank M
  have r4 := h.outputs_le
  linarith

/-- The four edges of a tested square have rank at most three. -/
theorem square_rank {T : P → ℕ} (hT : ∀ s, Tee X D ι U s (T s)) (q : Q) :
    X.F {T (D.x q),T (D.y q),T (D.u q),T (D.v q)} ≤ 3 := by
  have fr := h.frame hU
  have inj := (D.node q).injective
  have ne {i j : Node} (hij : i ≠ j) : D.node q i ≠ D.node q j := fun e => hij (inj e)
  have tx (k) := touches_iff (k:=k) (D.xedge q)
  have ty (k) := touches_iff (k:=k) (D.yedge q)
  have tu (k) := touches_iff (k:=k) (D.uedge q)
  have tv (k) := touches_iff (k:=k) (D.vedge q)
  have n01 := ne (show (0:Node) ≠ 1 by decide)
  have n02 := ne (show (0:Node) ≠ 2 by decide)
  have n03 := ne (show (0:Node) ≠ 3 by decide)
  have n12 := ne (show (1:Node) ≠ 2 by decide)
  have n13 := ne (show (1:Node) ≠ 3 by decide)
  have n23 := ne (show (2:Node) ≠ 3 by decide)
  set x := D.x q
  set y := D.y q
  set u := D.u q
  set v := D.v q
  have dxv : ∀ i, D.touches i x → ¬ D.touches i v := by
    intro i hi hv
    rw [tx] at hi
    rw [tv] at hv
    grind
  have dyu : ∀ i, D.touches i y → ¬ D.touches i u := by
    intro i hi hu
    rw [ty] at hi
    rw [tu] at hu
    grind
  have apart {p r : P} (k : Node) (h1 : D.touches k p) (h2 : ¬ D.touches k r) : p ≠ r := by
    rintro rfl
    exact h2 h1
  have hxv : x ≠ v := apart _ ((tx _).mpr (.inl rfl)) (dxv _ ((tx _).mpr (.inl rfl)))
  have hyu : y ≠ u := apart _ ((ty _).mpr (.inl rfl)) (dyu _ ((ty _).mpr (.inl rfl)))
  have hxy : x ≠ y := apart _ ((tx _).mpr (.inl rfl)) (by rw [ty]; grind)
  have hxu : x ≠ u := apart _ ((tx _).mpr (.inr rfl)) (by rw [tu]; grind)
  have hyv : y ≠ v := apart _ ((ty _).mpr (.inl rfl)) (by rw [tv]; grind)
  have huv : u ≠ v := apart _ ((tu _).mpr (.inl rfl)) (by rw [tv]; grind)
  let S4 : Finset P := {x,y,u,v}
  have c4 : #S4 = 4 := by
    simp only [S4]
    rw [card_insert_of_notMem (by simp [hxy,hxu,hxv]),
      card_eq_three.mpr ⟨y,u,v,hyu,hyv,huv,rfl⟩]
  let S : Finset P := univ \ S4
  have cS : (#S:ℝ) = #(univ : Finset P) - 4 := by
    have h1 := card_sdiff_add_card_eq_card (subset_univ S4)
    rw [c4] at h1
    rw [← h1]
    push_cast
    ring
  have hS {t : P} : t ∈ S ↔ t ≠ x ∧ t ≠ y ∧ t ≠ u ∧ t ≠ v := by simp [S,S4]
  let B := outputs ι ∪ on ι S
  -- upper bound from the request for the square
  have up : X.F (at' ι data ∪ B) ≤ mu X ι data + #S + 3 := by
    let E := {ι (out 1),ι (out 2),ι (out 3)} ∪ (at' ι data ∪ on ι S)
    have hd (i : Node) (k : L) : X.Cl E (ι (datum i k)) :=
      cl_datum (subset_union_left.trans subset_union_right) (by simp)
    have hm {t : P} (ht : t ∈ S) : X.Cl E (ι (mask t)) :=
      on_cl (subset_union_right.trans subset_union_right) ht
    have hq {i : Node} (hi : i ≠ 0) : X.Cl E (ι (out i)) := by
      apply Cl.mem
      apply mem_union_left
      have : i = 1 ∨ i = 2 ∨ i = 3 := by revert i; decide
      rcases this with rfl|rfl|rfl <;> simp
    have h0 : X.Cl E (ι (out 0)) := h.square q hd (fun t h1 h2 h3 h4 => hm (hS.mpr ⟨h1,h2,h3,h4⟩))
      fun i hi => hq hi
    have r : X.F (at' ι data ∪ B) ≤ X.F E := by
      apply Space.rank_le
      intro b hb
      rcases mem_union.mp hb with hb|hb
      · exact Cl.mem (mem_union_right _ (mem_union_left _ hb))
      rcases mem_union.mp hb with hb|hb
      · refine outputs_all (fun i => ?_) b hb
        by_cases e : i = 0
        · exact e ▸ h0
        exact hq e
      exact Cl.mem (mem_union_right _ (mem_union_right _ hb))
    have r1 := X.join {ι (out 1),ι (out 2),ι (out 3)} (at' ι data ∪ on ι S)
    have r2 := X.add_one (ι (out 1)) {ι (out 2),ι (out 3)}
    have r3 := X.pair_le (ι (out 2)) (ι (out 3))
    have r4 := X.join (at' ι data) (on ι S)
    have r5 := h.on_rank S
    have r6 : X.F (at' ι data) = mu X ι data := rfl
    linarith [h.unit (out 1),h.unit (out 2),h.unit (out 3)]
  -- lower bound, by recovering the masks around the square
  have low : mu X ι data + #(univ : Finset P) ≤ X.F (at' ι data ∪ B) + 1 := by
    let E := insert (ι (mask x)) (at' ι data ∪ B)
    have hB : at' ι data ∪ B ⊆ E := subset_insert _ _
    have hd (i : Node) (k : L) : X.Cl E (ι (datum i k)) :=
      cl_datum (subset_union_left.trans hB) (by simp)
    have ho (i : Node) : X.Cl E (ι (out i)) :=
      Cl.mem (hB (mem_union_right _ (mem_union_left _ (mem_outputs i))))
    have hm {t : P} (h1 : t ≠ x) (h2 : t ≠ y) (h3 : t ≠ u) (h4 : t ≠ v) :
        X.Cl E (ι (mask t)) :=
      on_cl ((subset_union_right.trans subset_union_right).trans hB) (hS.mpr ⟨h1,h2,h3,h4⟩)
    have mx : X.Cl E (ι (mask x)) := Cl.mem (mem_insert_self _ _)
    have mu' : X.Cl E (ι (mask u)) := by
      refine h.row_mask (D.node q 0) u ((tu _).mpr (.inl rfl)) (hd _) (fun t ht hn => ?_) (ho _)
      by_cases e : t = x
      · exact e ▸ mx
      refine hm e ?_ hn ?_
      · rintro rfl; rw [ty] at ht; grind
      rintro rfl; rw [tv] at ht; grind
    have my : X.Cl E (ι (mask y)) := by
      refine h.row_mask (D.node q 1) y ((ty _).mpr (.inl rfl)) (hd _) (fun t ht hn => ?_) (ho _)
      by_cases e : t = x
      · exact e ▸ mx
      refine hm e hn ?_ ?_
      · rintro rfl; rw [tu] at ht; grind
      rintro rfl; rw [tv] at ht; grind
    have mv : X.Cl E (ι (mask v)) := by
      refine h.row_mask (D.node q 2) v ((tv _).mpr (.inr rfl)) (hd _) (fun t ht hn => ?_) (ho _)
      by_cases e : t = y
      · exact e ▸ my
      refine hm ?_ e ?_ hn
      · rintro rfl; rw [tx] at ht; grind
      rintro rfl; rw [tu] at ht; grind
    have r := h.full_rank (A:=E) (S:=univ) hd (fun t _ => by
      by_cases e1 : t = x
      · exact e1 ▸ mx
      by_cases e2 : t = y
      · exact e2 ▸ my
      by_cases e3 : t = u
      · exact e3 ▸ mu'
      by_cases e4 : t = v
      · exact e4 ▸ mv
      exact hm e1 e2 e3 e4)
    linarith [X.add_one (ι (mask x)) (at' ι data ∪ B),h.unit (mask x)]
  have rB : #(univ : Finset P) ≤ X.F B := by
    have r1 := h.free (J:=univ.image U) (by
      intro b hb
      obtain ⟨i,-,rfl⟩ := mem_image.mp hb
      exact joint_data hU i) univ
    have r2 : X.F (univ.image U ∪ on ι univ) ≤ X.F (on ι S4 ∪ B) := by
      have hall (t : P) : X.Cl (on ι S4 ∪ B) (ι (mask t)) := by
        by_cases e : t ∈ S4
        · exact on_cl subset_union_left e
        exact on_cl (subset_union_right.trans subset_union_right) (by simp [S,e])
      apply Space.rank_le
      intro b hb
      rcases mem_union.mp hb with hb|hb
      · obtain ⟨i,-,rfl⟩ := mem_image.mp hb
        refine cut (B:=insert (ι (out i)) (at' ι masks)) ?_ (hU i).out
        intro b hb
        rcases mem_insert.mp hb with rfl|hb
        · exact Cl.mem (mem_union_right _ (mem_union_left _ (mem_outputs i)))
        exact on_all (S:=univ) (fun t _ => hall t) b hb
      exact on_all (fun t _ => hall t) b hb
    have r3 := X.join (on ι S4) B
    have r4 := h.on_rank S4
    rw [c4] at r4
    push_cast at r4
    linarith [fr.total]
  have m1 := h.matching hU (hT x) (hT v) dxv S (by simp [hS]) (by simp [hS])
  have m2 := h.matching hU (hT y) (hT u) dyu S (by simp [hS]) (by simp [hS])
  have j := X.merge ({T x,T v} ∪ B) ({T y,T u} ∪ B) (U:={T x,T y,T u,T v} ∪ B) (T:=B)
    (by grind) (by grind)
  have m := meet (X:=X) (A:=at' ι data) (B:={T x,T y,T u,T v} ∪ B) (T:={T x,T y,T u,T v})
    (U:=at' ι data ∪ B) (by
      simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
      exact ⟨tee_data hU (hT x),tee_data hU (hT y),tee_data hU (hT u),tee_data hU (hT v)⟩)
    (fun b hb => Cl.mem (mem_union_left _ hb)) (by
      intro b hb
      rcases mem_union.mp hb with hb|hb
      · exact Cl.mem (mem_union_left _ hb)
      exact Cl.mem (mem_union_right _ (mem_union_right _ hb)))
  have r6 : X.F (at' ι data) = mu X ι data := rfl
  linarith

/-- The edges of the unit port and the marked port are independent. -/
theorem marked_rank {T : P → ℕ} (hT : ∀ s, Tee X D ι U s (T s)) :
    2 ≤ X.F {T D.unitPort,T D.marked} := by
  have fr := h.frame hU
  set e := D.unitPort
  set w := D.marked
  have hne : e ≠ w := D.distinct
  let M : Finset P := (univ.erase e).erase w
  have hM {t : P} (h1 : t ≠ e) (h2 : t ≠ w) : t ∈ M := by simp [M,h1,h2]
  let m : ℝ := #(univ : Finset P)
  have cM : (#M:ℝ) = m - 2 := by
    have h1 : #M + 2 = #(univ : Finset P) := by
      unfold M
      have h1 := card_erase_add_one (mem_univ e)
      have h2 := card_erase_add_one (show w ∈ univ.erase e by simp [hne.symm])
      omega
    unfold m
    rw [← h1]
    push_cast
    ring
  let B : Finset ℕ := {ι (out 0),ι (out 2)} ∪ on ι M
  have rB : X.F B ≤ m := by
    linarith [X.join {ι (out 0),ι (out 2)} (on ι M),X.pair_le (ι (out 0)) (ι (out 2)),
      h.unit (out 0),h.unit (out 2),h.on_rank M]
  have hBo {E : Finset ℕ} (hE : B ⊆ E) : X.Cl E (ι (out 0)) ∧ X.Cl E (ι (out 2)) :=
    ⟨Cl.mem (hE (by simp [B])),Cl.mem (hE (by simp [B]))⟩
  have hBm {E : Finset ℕ} (hE : B ⊆ E) {t : P} (ht : t ∈ M) : X.Cl E (ι (mask t)) :=
    on_cl (subset_union_right.trans hE) ht
  have find {s s' : P} (ha : D.a s = 0) (hb : D.b s = 2) (hs : ∀ t, t ≠ s → t ≠ s' → t ∈ M) :
      X.Cl (insert (ι (mask s')) B) (T s) := by
    have t := (hT s).outs
    rw [ha,hb] at t
    refine cut ?_ t
    intro b hb
    rcases mem_union.mp hb with hb|hb
    · obtain ⟨h0,h2⟩ := hBo (subset_insert (ι (mask s')) B)
      simp only [mem_insert,mem_singleton] at hb
      rcases hb with rfl|rfl
      · exact h0
      exact h2
    refine on_all (fun t ht => ?_) b hb
    by_cases e1 : t = s'
    · subst e1
      exact Cl.mem (mem_insert_self _ _)
    exact hBm (subset_insert _ _) (hs t (mem_erase.mp ht).1 e1)
  have fe : X.Cl (insert (ι (mask w)) B) (T e) :=
    find D.unitEdge.1 D.unitEdge.2.1 fun t h1 h2 => hM h1 h2
  have fw : X.Cl (insert (ι (mask e)) B) (T w) :=
    find D.markEdge.1 D.markEdge.2 fun t h1 h2 => hM h2 h1
  have rw' : X.F (insert (ι (mask w)) B) ≤ m + 1 := by
    linarith [X.add_one (ι (mask w)) B,h.unit (mask w)]
  have re' : X.F (insert (ι (mask e)) B) ≤ m + 1 := by
    linarith [X.add_one (ι (mask e)) B,h.unit (mask e)]
  -- the data and `B` determine everything
  have single (s : P) : m + 1 ≤ X.F (insert (T s) B) := by
    have mt := meet (X:=X) (A:=at' ι data) (B:=insert (T s) B) (T:={T s})
      (U:=at' ι data ∪ on ι univ) (by simpa using tee_data hU (hT s)) (by simp [Cl.mem]) (by
        have hE : B ⊆ at' ι data ∪ insert (T s) B := (subset_insert _ _).trans subset_union_right
        have hd (i : Node) (k : L) : X.Cl (at' ι data ∪ insert (T s) B) (ι (datum i k)) :=
          cl_datum subset_union_left (by simp)
        obtain ⟨h0,h2⟩ := hBo hE
        have mw := h.pair hd (fun t h1 h2 => hBm hE (hM h1 h2)) h0 h2
        have me := h.row_mask 0 e (.inl D.unitEdge.1) (hd 0) (fun t _ hn => by
          by_cases e1 : t = w
          · exact e1 ▸ mw
          exact hBm hE (hM hn e1)) h0
        intro b hb
        rcases mem_union.mp hb with hb|hb
        · exact Cl.mem (mem_union_left _ hb)
        refine on_all (fun t _ => ?_) b hb
        by_cases e1 : t = w
        · exact e1 ▸ mw
        by_cases e2 : t = e
        · exact e2 ▸ me
        exact hBm hE (hM e2 e1))
    have r1 := h.full_rank (A:=at' ι data ∪ on ι univ) (S:=univ)
      (fun j k => cl_datum subset_union_left (by simp))
      (fun t _ => on_cl subset_union_right (mem_univ t))
    have r2 : X.F (at' ι data) = mu X ι data := rfl
    rw [(hT s).edge.unit] at mt
    linarith
  have both : m + 2 ≤ X.F (insert (ι (mask w)) B ∪ insert (ι (mask e)) B) := by
    have r1 := h.free (J:={U 0,U 2}) (by
      simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
      exact ⟨joint_data hU 0,joint_data hU 2⟩) univ
    have r2 : X.F ({U 0,U 2} ∪ on ι univ) ≤
        X.F (insert (ι (mask w)) B ∪ insert (ι (mask e)) B) := by
      have hE : B ⊆ insert (ι (mask w)) B ∪ insert (ι (mask e)) B :=
        (subset_insert _ _).trans subset_union_left
      have hall (t : P) : X.Cl (insert (ι (mask w)) B ∪ insert (ι (mask e)) B) (ι (mask t)) := by
        by_cases e1 : t = w
        · subst e1; exact Cl.mem (by simp)
        by_cases e2 : t = e
        · subst e2; exact Cl.mem (by simp)
        exact hBm hE (hM e2 e1)
      have hj (i : Node) (ho : X.Cl (insert (ι (mask w)) B ∪ insert (ι (mask e)) B) (ι (out i))) :
          X.Cl (insert (ι (mask w)) B ∪ insert (ι (mask e)) B) (U i) := by
        refine cut (B:=insert (ι (out i)) (at' ι masks)) ?_ (hU i).out
        intro b hb
        rcases mem_insert.mp hb with rfl|hb
        · exact ho
        exact on_all (S:=univ) (fun t _ => hall t) b hb
      apply Space.rank_le
      intro b hb
      rcases mem_union.mp hb with hb|hb
      · simp only [mem_insert,mem_singleton] at hb
        rcases hb with rfl|rfl
        · exact hj 0 (hBo hE).1
        exact hj 2 (hBo hE).2
      exact on_all (fun t _ => hall t) b hb
    linarith [two fr (show (0:Fin 4) ≠ 2 by decide)]
  have s1 := meet (X:=X) (A:=insert (T w) (insert (ι (mask w)) B)) (B:=insert (ι (mask e)) B)
    (T:=insert (T w) B) (U:=insert (ι (mask w)) B ∪ insert (ι (mask e)) B)
    (fun b hb => Cl.mem (by grind)) (by
      intro b hb
      rcases mem_insert.mp hb with rfl|hb
      · exact fw
      exact Cl.mem (mem_insert_of_mem hb)) (fun b hb => Cl.mem (by grind))
  have s2 := meet (X:=X) (A:=insert (ι (mask w)) B) (B:={T e,T w} ∪ B) (T:=insert (T e) B)
    (U:=insert (T w) (insert (ι (mask w)) B)) (by
      intro b hb
      rcases mem_insert.mp hb with rfl|hb
      · exact fe
      exact Cl.mem (mem_insert_of_mem hb)) (fun b hb => Cl.mem (by grind))
    (fun b hb => Cl.mem (by grind))
  linarith [single e,single w,X.join {T e,T w} B]

end

/-- A diagram of rate six contains four joints, an edge for each port, a plane relation for each
    square, and an independent marked pair. -/
theorem _root_.RateCut.Force.skeleton {L P Q : Type} [Fintype L] [Fintype P] {D : Diagram L P Q}
    (h : D.board.atMost 6) : ∃ (X : Space) (U : Fin 4 → ℕ) (T : P → ℕ), X.Frame U ∧
      (∀ s, X.Edge U (D.a s) (D.b s) (T s)) ∧
      (∀ q, X.F {T (D.x q),T (D.y q),T (D.u q),T (D.v q)} ≤ 3) ∧
      2 ≤ X.F {T D.unitPort,T D.marked} := by
  obtain ⟨X,ι,r⟩ := rules h
  choose U hU using r.exists_joint
  choose T hT using r.exists_tee hU
  exact ⟨X,U,T,r.frame hU,fun s => (hT s).edge,r.square_rank hU hT,r.marked_rank hU hT⟩

end RateCut.Force.Rules
