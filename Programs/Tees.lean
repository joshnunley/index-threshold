import Programs.Joints

/-! One edge for each port, the relation of each square, and the independence of the marked pair. -/

namespace RateCut.Force.Rules
open Finset Source Mark Space
open scoped Classical
noncomputable section

variable {L P Q : Type} [Fintype L] [Fintype P] {D : Diagram L P Q}
  {X : Space} {ι : Mark L P → ℕ} (h : Rules X D ι) {A : Finset ℕ}
  {U : Fin 4 → ℕ} (hU : ∀ i, Joint X D ι i (U i))

variable (ι) in
/-- The masks at a set of ports. -/
def on (S : Finset P) : Finset ℕ := at' (L:=L) ι (S.image .inr)

omit [Fintype L] [Fintype P] in
lemma on_cl {S : Finset P} (hS : on ι S ⊆ A) {s : P} (hs : s ∈ S) : X.Cl A (ι (mask s)) :=
  cl_mask hS (mem_image_of_mem _ hs)

omit [Fintype L] in
lemma on_univ : on ι (univ : Finset P) = at' ι masks := rfl

omit [Fintype P] in
lemma data_on (S : Finset P) : Disjoint (data : Finset (Base L P)) (S.image .inr) := by
  rw [disjoint_left]
  simp

include h

lemma on_rank (S : Finset P) : X.F (on ι S) = #S := by
  have := h.mu_eq (S.image .inr)
  rwa [card_image_of_injective _ Sum.inr_injective] at this

/-- Data and some masks, with everything they determine. -/
lemma full_rank {S : Finset P} (hA : ∀ i k, X.Cl A (ι (datum i k)))
    (hS : ∀ s ∈ S, X.Cl A (ι (mask s))) : mu X ι data + #S ≤ X.F A := by
  have r := h.mu_union (data_on (L:=L) S)
  have r1 : mu X ι (S.image .inr) = #S := h.on_rank S
  rw [← r1,← r]
  apply Space.rank_le
  apply at_cl
  intro b hb
  rcases mem_union.mp hb with hb|hb
  · obtain ⟨⟨i,k⟩,rfl⟩ := mem_data.mp hb
    exact hA i k
  obtain ⟨s,hs,rfl⟩ := mem_image.mp hb
  exact hS s hs

/-- What the data determine is independent of the masks. -/
lemma free {J : Finset ℕ} (hJ : ∀ j ∈ J, X.Cl (at' ι data) j) (S : Finset P) :
    X.F J + #S ≤ X.F (J ∪ on ι S) := by
  have r := h.indep (data_on (L:=L) S) hJ
  have r1 : mu X ι (S.image .inr) = #S := h.on_rank S
  rw [r1] at r
  exact r

include hU

lemma mask_local {i : Node} {s : P} (hs : D.touches i s) :
    X.Cl ({U i,ι (out i)} ∪ on ι (univ.erase s)) (ι (mask s)) := by
  set Z := {U i,ι (out i)} ∪ on ι (univ.erase s) with hZ
  have hoZ : on ι (univ.erase s) ⊆ Z := subset_union_right
  refine back (A:=insert (U i) (at' ι masks)) (B:=Z) ?_ ?_ _
    (mem_insert_of_mem (mem_image_of_mem (ι ∘ place) (show (.inr s : Base L P) ∈ masks by simp)))
  · intro b hb
    simp only [hZ,mem_union,mem_insert,mem_singleton] at hb
    rcases hb with (rfl|rfl)|hb
    · exact Cl.mem (mem_insert_self _ _)
    · exact h.joint_out (hU i)
    refine Cl.mem (mem_insert_of_mem (image_subset_image ?_ hb))
    rw [masks]
    exact image_subset_image (subset_univ _)
  have m := meet (X:=X) (A:=at' ι data) (B:=Z) (T:={U i}) (U:=at' ι data ∪ on ι univ)
    (by simpa using joint_data hU i) (by simp [hZ,Cl.mem]) (by
      have hd (j : Node) (k : L) : X.Cl (at' ι data ∪ Z) (ι (datum j k)) :=
        cl_datum subset_union_left (by simp)
      have hm (t : P) : X.Cl (at' ι data ∪ Z) (ι (mask t)) := by
        have ht (t : P) (ht : t ≠ s) : X.Cl (at' ι data ∪ Z) (ι (mask t)) :=
          on_cl (hoZ.trans subset_union_right) (by simp [ht])
        by_cases e : t = s
        · subst e
          exact h.row_mask i t hs (hd i) (fun t' _ e => ht t' e) (Cl.mem (by simp [hZ]))
        exact ht t e
      intro b hb
      rcases mem_union.mp hb with hb|hb
      · exact Cl.mem (mem_union_left _ hb)
      obtain ⟨c,hc,rfl⟩ := mem_image.mp hb
      obtain ⟨t,-,rfl⟩ := mem_image.mp hc
      exact hm t)
  have r1 := h.full_rank (A:=at' ι data ∪ on ι univ) (S:=univ)
    (fun j k => cl_datum subset_union_left (by simp))
    (fun t _ => on_cl subset_union_right (mem_univ t))
  have r2 := X.add_one (U i) (at' ι masks)
  have r3 : X.F (at' ι masks) = #(univ : Finset P) := h.on_rank univ
  rw [(hU i).unit] at m r2
  unfold mu at r1
  linarith

/-- An edge between the joints of a port that the two outputs determine from the other masks. -/
structure Tee (X : Space) (D : Diagram L P Q) (ι : Mark L P → ℕ) (U : Fin 4 → ℕ) (s : P)
    (τ : ℕ) : Prop where
  edge : X.Edge U (D.a s) (D.b s) τ
  outs : X.Cl ({ι (out (D.a s)),ι (out (D.b s))} ∪ on ι (univ.erase s)) τ

lemma exists_tee (s : P) : ∃ τ, Tee X D ι U s τ := by
  have fr := h.frame hU
  let a := D.a s
  let b := D.b s
  have hab : a ≠ b := D.sides s
  let K : Finset (Base L P) := (data.erase (.inl (a,D.e))).erase (.inl (b,D.lab s))
  let A : Finset ℕ := {U a,U b}
  let B : Finset ℕ := {ι (out a),ι (out b)} ∪ on ι (univ.erase s)
  let C : Finset ℕ := insert (ι weighted) (at' ι K)
  let m : ℝ := #(univ : Finset P)
  let d : ℝ := mu X ι data
  have hm : (#(univ.erase s) : ℝ) = m - 1 := by
    rw [card_erase_of_mem (mem_univ s),Nat.cast_sub (card_pos.mpr ⟨s,mem_univ s⟩),Nat.cast_one]
  have touchA : D.touches a s := .inl rfl
  have touchB : D.touches b s := .inr rfl
  have rA : X.F A = 2 := two fr hab
  have dK {i : Node} {k : L} (h1 : (i,k) ≠ (a,D.e)) (h2 : (i,k) ≠ (b,D.lab s)) :
      (.inl (i,k) : Base L P) ∈ K := by
    simp only [K,mem_erase,ne_eq,Sum.inl.injEq,mem_data]
    exact ⟨h2,h1,_,rfl⟩
  have rC : X.F C ≤ d - 1 := by
    have h1 : mu X ι K = d - 1 - 1 := by
      unfold K
      rw [h.mu_erase (by simp [hab.symm]),h.mu_erase (by simp)]
    have h2 := X.add_one (ι weighted) (at' ι K)
    unfold mu at h1
    linarith [h.unit weighted]
  have recA {E : Finset ℕ} {i : Node} (h1 : D.touches i s) (hu : X.Cl E (U i))
      (hy : X.Cl E (ι (out i))) (hE : on ι (univ.erase s) ⊆ E) (t : P) :
      X.Cl E (ι (mask t)) := by
    by_cases e : t = s
    · subst e
      refine cut (B:={U i,ι (out i)} ∪ on ι (univ.erase t)) ?_ (h.mask_local hU h1)
      intro b hb
      simp only [mem_union,mem_insert,mem_singleton] at hb
      rcases hb with (rfl|rfl)|hb
      · exact hu
      · exact hy
      exact Cl.mem (hE hb)
    exact on_cl hE (by simp [e])
  have outOf {E : Finset ℕ} (i : Node) (hu : X.Cl E (U i))
      (hE : ∀ t, X.Cl E (ι (mask t))) : X.Cl E (ι (out i)) := by
    refine cut (B:=insert (U i) (at' ι masks)) ?_ (h.joint_out (hU i))
    intro b hb
    rcases mem_insert.mp hb with rfl|hb
    · exact hu
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hb
    obtain ⟨t,rfl⟩ := mem_masks.mp hc
    exact hE t
  have jointOf {E : Finset ℕ} (i : Node) (hy : X.Cl E (ι (out i)))
      (hE : ∀ t, X.Cl E (ι (mask t))) : X.Cl E (U i) := by
    refine cut (B:=insert (ι (out i)) (at' ι masks)) ?_ (hU i).out
    intro b hb
    rcases mem_insert.mp hb with rfl|hb
    · exact hy
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hb
    obtain ⟨t,rfl⟩ := mem_masks.mp hc
    exact hE t
  -- both joints and all masks
  have rM : X.F (A ∪ on ι univ) = 2 + m := by
    apply le_antisymm
    · linarith [X.join A (on ι univ),h.on_rank univ]
    have := h.free (J:=A) (by
      simp only [A,mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
      exact ⟨joint_data hU a,joint_data hU b⟩) univ
    linarith
  have rB : X.F B = 1 + m := by
    apply le_antisymm
    · linarith [X.join {ι (out a),ι (out b)} (on ι (univ.erase s)),h.on_rank (univ.erase s),
        X.pair_le (ι (out a)) (ι (out b)),h.unit (out a),h.unit (out b)]
    have h1 : X.F (A ∪ on ι univ) ≤ X.F (insert (ι (mask s)) B) := by
      have hB : B ⊆ insert (ι (mask s)) B := subset_insert _ _
      have hall (t : P) : X.Cl (insert (ι (mask s)) B) (ι (mask t)) := by
        by_cases e : t = s
        · subst e
          exact Cl.mem (mem_insert_self _ _)
        exact on_cl (subset_union_right.trans hB) (by simp [e])
      apply Space.rank_le
      intro b' hb
      simp only [A,mem_union,mem_insert,mem_singleton] at hb
      rcases hb with (rfl|rfl)|hb
      · exact jointOf a (Cl.mem (by simp [B])) hall
      · exact jointOf b (Cl.mem (by simp [B])) hall
      obtain ⟨c,hc,rfl⟩ := mem_image.mp hb
      obtain ⟨t,-,rfl⟩ := mem_image.mp hc
      exact hall t
    linarith [X.add_one (ι (mask s)) B,h.unit (mask s)]
  have rAB : X.F (A ∪ B) = 2 + m := by
    rw [← rM]
    apply le_antisymm <;> apply Space.rank_le
    · have hall (t : P) : X.Cl (A ∪ on ι univ) (ι (mask t)) := on_cl subset_union_right (mem_univ t)
      intro b' hb
      simp only [B,mem_union,mem_insert,mem_singleton] at hb
      rcases hb with hb|(rfl|rfl)|hb
      · exact Cl.mem (mem_union_left _ hb)
      · exact outOf a (Cl.mem (by simp [A])) hall
      · exact outOf b (Cl.mem (by simp [A])) hall
      obtain ⟨c,hc,rfl⟩ := mem_image.mp hb
      obtain ⟨t,-,rfl⟩ := mem_image.mp hc
      exact hall t
    intro b' hb
    rcases mem_union.mp hb with hb|hb
    · exact Cl.mem (mem_union_left _ hb)
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hb
    obtain ⟨t,-,rfl⟩ := mem_image.mp hc
    exact recA touchA (Cl.mem (by simp [A])) (Cl.mem (by simp))
      (subset_union_right.trans subset_union_right) t
  have rAC : X.F (A ∪ C) ≤ d := by
    apply Space.rank_le
    intro b' hb
    simp only [A,C,mem_union,mem_insert,mem_singleton] at hb
    rcases hb with (rfl|rfl)|rfl|hb
    · exact joint_data hU a
    · exact joint_data hU b
    · exact h.weighted_out fun j k => cl_datum subset_rfl (by simp)
    exact Cl.mem (image_subset_image ((erase_subset _ _).trans (erase_subset _ _)) hb)
  have rBC : X.F (B ∪ C) ≤ X.F C + m := by
    have h1 : X.F (B ∪ C) ≤ X.F (insert (ι (out b)) (C ∪ on ι (univ.erase s))) := by
      have hE : C ∪ on ι (univ.erase s) ⊆ insert (ι (out b)) (C ∪ on ι (univ.erase s)) :=
        subset_insert _ _
      apply Space.rank_le
      intro b' hb
      simp only [B,mem_union,mem_insert,mem_singleton] at hb
      rcases hb with ((rfl|rfl)|hb)|hb
      · refine h.port s (fun i k h1 h2 => cl_datum (S:=K) ?_ (dK h1 h2)) (fun t ht => ?_) ?_ ?_
        · exact ((subset_insert _ _).trans subset_union_left).trans hE
        · exact on_cl (subset_union_right.trans hE) (by simp [ht])
        · exact Cl.mem (hE (by simp [C]))
        exact Cl.mem (mem_insert_self _ _)
      · exact Cl.mem (mem_insert_self _ _)
      · exact Cl.mem (hE (mem_union_right _ hb))
      exact Cl.mem (hE (mem_union_left _ hb))
    linarith [X.add_one (ι (out b)) (C ∪ on ι (univ.erase s)),X.join C (on ι (univ.erase s)),
      h.on_rank (univ.erase s),h.unit (out b)]
  have rABC : d + m ≤ X.F (A ∪ (B ∪ C)) := by
    have hK : at' ι K ⊆ A ∪ (B ∪ C) :=
      (subset_insert _ _).trans (subset_union_right.trans subset_union_right)
    have hd (i : Node) (k : L) : X.Cl (A ∪ (B ∪ C)) (ι (datum i k)) := by
      have key (i : Node) (k₀ k : L) (hu : X.Cl (A ∪ (B ∪ C)) (U i))
          (hk : ∀ k', k' ≠ k₀ → (.inl (i,k') : Base L P) ∈ K) :
          X.Cl (A ∪ (B ∪ C)) (ι (datum i k)) := by
        refine cut (B:=insert (U i) (at' ι ((row i).erase (.inl (i,k₀))))) ?_
          (h.joint_row (hU i) k₀ k)
        intro b' hb
        rcases mem_insert.mp hb with rfl|hb
        · exact hu
        obtain ⟨c,hc,rfl⟩ := mem_image.mp hb
        obtain ⟨hc,hr⟩ := mem_erase.mp hc
        obtain ⟨k',rfl⟩ := mem_row.mp hr
        exact cl_datum hK (hk k' fun e => hc (by rw [e]))
      by_cases ha : i = a
      · subst ha
        exact key a D.e k (Cl.mem (by simp [A])) fun k' hk => dK (by simpa using hk)
          (by simp [hab])
      by_cases hb : i = b
      · subst hb
        exact key b (D.lab s) k (Cl.mem (by simp [A])) fun k' hk => dK (by simp [hab.symm])
          (by simpa using hk)
      exact cl_datum hK (dK (by simp [ha]) (by simp [hb]))
    exact h.full_rank hd fun t _ => recA touchA (Cl.mem (by simp [A])) (Cl.mem (by simp))
      ((subset_union_right (s₁:={ι (out a),ι (out b)})).trans
        (subset_union_left.trans subset_union_right)) t
  obtain ⟨τ,tA,tB,-,tr⟩ := X.common A B C (by linarith) (by linarith) (by linarith)
  have unit : X.F {τ} = 1 := by linarith
  have side {i : Node} (h1 : D.touches i s) (hi : ι (out i) ∈ B) :
      2 ≤ X.F {U i,τ} := by
    have mt := meet (X:=X) (A:={U i,τ}) (B:=B) (T:={τ}) (U:=A ∪ on ι univ)
      (by simp [Cl.mem]) (by simp only [mem_singleton,forall_eq]; exact tB.le) (by
        have hall := recA (E:={U i,τ} ∪ B) h1 (Cl.mem (by simp)) (Cl.mem (mem_union_right _ hi))
          (subset_union_right.trans subset_union_right)
        intro b' hb
        simp only [A,mem_union,mem_insert,mem_singleton] at hb
        rcases hb with (rfl|rfl)|hb
        · exact jointOf a (Cl.mem (by simp [B])) hall
        · exact jointOf b (Cl.mem (by simp [B])) hall
        obtain ⟨c,hc,rfl⟩ := mem_image.mp hb
        obtain ⟨t,-,rfl⟩ := mem_image.mp hc
        exact hall t)
    linarith
  exact ⟨τ,⟨unit,tA.le,side touchA (by simp [B,a]),side touchB (by simp [B,b])⟩,tB.le⟩

end
end RateCut.Force.Rules
