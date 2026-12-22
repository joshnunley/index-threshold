import Programs.Rules

/-! Four joints and one edge for each port of a diagram of rate six. -/

namespace RateCut.Force.Rules
open Finset Source Mark Space
open scoped Classical
noncomputable section

variable {L P Q : Type} [Fintype L] [Fintype P] {D : Diagram L P Q}
  {X : Space} {ι : Mark L P → ℕ} (h : Rules X D ι) {A : Finset ℕ}

def row (i : Node) : Finset (Base L P) := univ.image fun k => .inl (i,k)
def data : Finset (Base L P) := univ.image .inl
def masks : Finset (Base L P) := univ.image .inr

omit [Fintype P] in
@[simp] lemma mem_row {i : Node} {b : Base L P} : b ∈ row i ↔ ∃ k, .inl (i,k) = b := by simp [row]
omit [Fintype P] in
@[simp] lemma mem_data {b : Base L P} : b ∈ data ↔ ∃ p, .inl p = b := by simp [data]
omit [Fintype L] in
@[simp] lemma mem_masks {b : Base L P} : b ∈ masks ↔ ∃ s, .inr s = b := by simp [masks]

omit [Fintype L] [Fintype P] in
lemma cl_at {S : Finset (Base L P)} (hS : at' ι S ⊆ A) {b : Base L P} (hb : b ∈ S) :
    X.Cl A (ι (place b)) := Cl.mem (hS (mem_image_of_mem _ hb))

omit [Fintype L] [Fintype P] in
lemma cl_datum {S : Finset (Base L P)} (hS : at' ι S ⊆ A) {i : Node} {k : L}
    (hb : .inl (i,k) ∈ S) : X.Cl A (ι (datum i k)) := cl_at hS hb

omit [Fintype L] [Fintype P] in
lemma cl_mask {S : Finset (Base L P)} (hS : at' ι S ⊆ A) {s : P}
    (hb : .inr s ∈ S) : X.Cl A (ι (mask s)) := cl_at hS hb

lemma row_masks (i : Node) : Disjoint (row i : Finset (Base L P)) masks := by
  rw [disjoint_left]
  simp

lemma data_masks : Disjoint (data : Finset (Base L P)) masks := by
  rw [disjoint_left]
  simp

lemma all_eq : (data ∪ masks : Finset (Base L P)) = univ := by
  ext (b|b) <;> simp

include h

/-- What depends on one set of positions is independent of the other positions. -/
lemma indep {S T : Finset (Base L P)} {J : Finset ℕ} (hd : Disjoint S T)
    (hJ : ∀ j ∈ J, X.Cl (at' ι S) j) : X.F J + mu X ι T ≤ X.F (J ∪ at' ι T) := by
  have m := meet (X:=X) (A:=at' ι S) (B:=J ∪ at' ι T) (T:=J) (U:=at' ι (S ∪ T)) hJ
    (fun j hj => Cl.mem (mem_union_left _ hj)) (at_cl fun b hb => by
      rcases mem_union.mp hb with hb|hb
      · exact cl_at subset_union_left hb
      exact cl_at (subset_union_right.trans subset_union_right) hb)
  have := h.mu_union hd
  unfold mu at *
  linarith

/-- One output and all masks have one unit more than the masks. -/
lemma out_low (i : Node) : mu X ι masks + 1 ≤ X.F (insert (ι (out i)) (at' ι masks)) := by
  let R : Finset (Base L P) := (row i).erase (.inl (i,D.e))
  have r : mu X ι (row i ∪ masks) ≤ X.F (insert (ι (out i)) (at' ι masks) ∪ at' ι R) := by
    have hm : at' ι masks ⊆ insert (ι (out i)) (at' ι masks) ∪ at' ι R := by grind
    have hR : at' ι R ⊆ insert (ι (out i)) (at' ι masks) ∪ at' ι R := subset_union_right
    have hk (k : L) (hk : k ≠ D.e) : X.Cl (insert (ι (out i)) (at' ι masks) ∪ at' ι R)
        (ι (datum i k)) := cl_datum hR (by simp [R,hk])
    apply Space.rank_le
    apply at_cl
    intro b hb
    rcases mem_union.mp hb with hb|hb
    · obtain ⟨k,rfl⟩ := mem_row.mp hb
      by_cases he : k = D.e
      · subst he
        exact h.row_datum i _ hk (fun t _ => cl_mask hm (by simp)) (Cl.mem (by simp))
      exact hk k he
    exact cl_at hm hb
  have r1 := X.join (insert (ι (out i)) (at' ι masks)) (at' ι R)
  have r2 := h.mu_union (row_masks (L:=L) (P:=P) i)
  have r3 : mu X ι R = _ := h.mu_erase (b:=.inl (i,D.e)) (by simp : _ ∈ row i)
  unfold mu at *
  linarith

/-- A unit that one row of data determines, and that the output determines from the masks. -/
structure Joint (X : Space) (D : Diagram L P Q) (ι : Mark L P → ℕ) (i : Node) (u : ℕ) :
    Prop where
  unit : X.F {u} = 1
  data : X.Cl (at' ι (row i)) u
  out : X.Cl (insert (ι (out i)) (at' ι masks)) u

lemma exists_joint (i : Node) : ∃ u, Joint X D ι i u := by
  let R : Finset (Base L P) := data \ row i
  have hR : row i ∪ R = data := by
    apply union_sdiff_of_subset
    intro b hb
    obtain ⟨k,rfl⟩ := mem_row.mp hb
    simp
  have uR : mu X ι data = mu X ι (row i) + mu X ι R := by
    rw [← h.mu_union disjoint_sdiff,hR]
  have uM := h.mu_union (row_masks (L:=L) (P:=P) i)
  have uA := h.mu_union (data_masks (L:=L) (P:=P))
  have dR (j : Node) (k : L) (hj : j ≠ i) : (.inl (j,k) : Base L P) ∈ R := by
    simp only [R,mem_sdiff,mem_data,mem_row,not_exists]
    exact ⟨⟨_,rfl⟩,fun k' e => hj (by simpa using (congrArg Prod.fst (Sum.inl_injective e)).symm)⟩
  -- the three sets
  let B := insert (ι (out i)) (at' ι masks)
  let C := insert (ι sum) (at' ι R)
  have rB : X.F B = mu X ι masks + 1 := by
    apply le_antisymm _ (h.out_low i)
    have := X.add_one (ι (out i)) (at' ι masks)
    unfold mu
    linarith [h.unit (out i)]
  have rC : X.F C = mu X ι R + 1 := by
    apply le_antisymm
    · have := X.add_one (ι sum) (at' ι R)
      unfold mu
      linarith [h.unit sum]
    let E : Finset (Base L P) := (row i).erase (.inl (i,D.e))
    have r : mu X ι (row i ∪ R) ≤ X.F (C ∪ at' ι E) := by
      apply Space.rank_le
      apply at_cl
      have hc : at' ι R ⊆ C ∪ at' ι E := (subset_insert _ _).trans subset_union_left
      have he : at' ι E ⊆ C ∪ at' ι E := subset_union_right
      have hall (j : Node) (k : L) (hk : (j,k) ≠ (i,D.e)) :
          X.Cl (C ∪ at' ι E) (ι (datum j k)) := by
        by_cases hj : j = i
        · subst hj
          exact cl_datum he (by simpa [E] using fun e => hk (by rw [e]))
        exact cl_datum hc (dR j k hj)
      rintro (⟨j,k⟩|s) hb
      · by_cases hk : (j,k) = (i,D.e)
        · obtain ⟨rfl,rfl⟩ := Prod.mk.inj hk
          exact h.sum_datum _ _ hall (Cl.mem (by simp [C]))
        exact hall j k hk
      simp [hR] at hb
    have r1 := X.join C (at' ι E)
    have r3 : mu X ι E = _ := h.mu_erase (b:=.inl (i,D.e)) (by simp : _ ∈ row i)
    have r4 := h.mu_union (S:=row i) (T:=R) disjoint_sdiff
    unfold mu at *
    linarith
  have rAB : X.F (at' ι (row i) ∪ B) = mu X ι (row i) + mu X ι masks := by
    rw [← uM]
    apply le_antisymm <;> apply Space.rank_le
    · have hr : at' ι (row i) ⊆ at' ι (row i ∪ masks) := image_subset_image subset_union_left
      have hm : at' ι masks ⊆ at' ι (row i ∪ masks) := image_subset_image subset_union_right
      intro b hb
      simp only [B,mem_union,mem_insert] at hb
      rcases hb with hb|rfl|hb
      · exact Cl.mem (hr hb)
      · exact h.row_out i (fun k => cl_datum hr (by simp)) fun s _ => cl_mask hm (by simp)
      exact Cl.mem (hm hb)
    apply at_cl
    intro b hb
    rcases mem_union.mp hb with hb|hb
    · exact cl_at subset_union_left hb
    exact cl_at ((subset_insert _ _).trans subset_union_right) hb
  have rAC : X.F (at' ι (row i) ∪ C) ≤ mu X ι (row i) + mu X ι R := by
    rw [← uR]
    apply Space.rank_le
    have hr : at' ι (row i) ⊆ at' ι data := hR ▸ image_subset_image subset_union_left
    have hm : at' ι R ⊆ at' ι data := hR ▸ image_subset_image subset_union_right
    intro b hb
    simp only [C,mem_union,mem_insert] at hb
    rcases hb with hb|rfl|hb
    · exact Cl.mem (hr hb)
    · exact h.sum_out fun j k => cl_datum subset_rfl (by simp)
    exact Cl.mem (hm hb)
  have rBC : X.F (B ∪ C) ≤ mu X ι R + 1 + mu X ι masks := by
    rw [← rC]
    refine le_trans (Space.rank_le ?_) (X.join C (at' ι masks))
    have hr : at' ι R ⊆ C ∪ at' ι masks := (subset_insert _ _).trans subset_union_left
    have hm : at' ι masks ⊆ C ∪ at' ι masks := subset_union_right
    intro b hb
    simp only [B,mem_union,mem_insert] at hb
    rcases hb with (rfl|hb)|hb
    · exact h.spread i (fun j k hj => cl_datum hr (dR j k hj)) (fun t => cl_mask hm (by simp))
        (Cl.mem (by simp [C]))
    · exact Cl.mem (hm hb)
    exact Cl.mem (mem_union_left _ hb)
  have rABC : mu X ι (row i) + mu X ι R + mu X ι masks ≤ X.F (at' ι (row i) ∪ (B ∪ C)) := by
    rw [← uR,← uA]
    apply Space.rank_le
    apply at_cl
    intro b hb
    rw [← hR] at hb
    rcases mem_union.mp hb with hb|hb
    · rcases mem_union.mp hb with hb|hb
      · exact cl_at subset_union_left hb
      exact cl_at ((subset_insert _ _).trans (subset_union_right.trans subset_union_right)) hb
    exact cl_at ((subset_insert _ _).trans (subset_union_left.trans subset_union_right)) hb
  have eA : X.F (at' ι (row i)) = mu X ι (row i) := rfl
  obtain ⟨u,uA,uB,-,ur⟩ := X.common (at' ι (row i)) B C (by linarith) (by linarith) (by linarith)
  exact ⟨u,⟨by linarith,uA.le,uB.le⟩⟩

variable {i : Node} {u : ℕ} (j : Joint X D ι i u)
include j

lemma joint_out : X.Cl (insert u (at' ι masks)) (ι (out i)) := by
  apply back (A:=insert (ι (out i)) (at' ι masks))
  · intro b hb
    rcases mem_insert.mp hb with rfl|hb
    · exact j.out
    exact Cl.mem (mem_insert_of_mem hb)
  · have h1 := h.indep (J:={u}) (row_masks (L:=L) (P:=P) i) (by simpa using j.data)
    have h2 := X.add_one (ι (out i)) (at' ι masks)
    rw [← insert_eq,j.unit] at h1
    unfold mu at h1
    linarith [h.unit (out i)]
  exact mem_insert_self _ _

/-- The joint and all but one position of its row recover the row. -/
lemma joint_row (k₀ k : L) :
    X.Cl (insert u (at' ι ((row i).erase (.inl (i,k₀))))) (ι (datum i k)) := by
  set E := insert u (at' ι ((row i).erase (.inl (i,k₀)))) with hE
  refine back (A:=at' ι (row i)) (B:=E) ?_ ?_ _
    (mem_image_of_mem (ι ∘ place) (show (.inl (i,k) : Base L P) ∈ row i by simp))
  · intro b hb
    rcases mem_insert.mp hb with rfl|hb
    · exact j.data
    exact Cl.mem (image_subset_image (erase_subset _ _) hb)
  have r : mu X ι (row i ∪ masks) ≤ X.F (E ∪ at' ι masks) := by
    have hm : at' ι masks ⊆ E ∪ at' ι masks := subset_union_right
    have hR : at' ι ((row i).erase (.inl (i,k₀))) ⊆ E ∪ at' ι masks :=
      (subset_insert _ _).trans subset_union_left
    have hk (k : L) (hk : k ≠ k₀) : X.Cl (E ∪ at' ι masks) (ι (datum i k)) :=
      cl_datum hR (by simp [hk])
    have ho : X.Cl (E ∪ at' ι masks) (ι (out i)) := (h.joint_out j).mono (by
      intro b hb
      rcases mem_insert.mp hb with rfl|hb
      · simp [hE]
      exact mem_union_right _ hb)
    apply Space.rank_le
    apply at_cl
    intro b hb
    rcases mem_union.mp hb with hb|hb
    · obtain ⟨k,rfl⟩ := mem_row.mp hb
      by_cases he : k = k₀
      · subst he
        exact h.row_datum i _ hk (fun t _ => cl_mask hm (by simp)) ho
      exact hk k he
    exact cl_at hm hb
  have r1 := X.join E (at' ι masks)
  have r2 := h.mu_union (row_masks (L:=L) (P:=P) i)
  unfold mu at *
  linarith

omit j
variable {U : Fin 4 → ℕ} (hU : ∀ i, Joint X D ι i (U i))
include hU

omit h in
lemma joint_data (i : Node) : X.Cl (at' ι data) (U i) :=
  (hU i).data.mono (image_subset_image (by
    intro b hb
    obtain ⟨k,rfl⟩ := mem_row.mp hb
    simp))

lemma frame : X.Frame U := by
  refine ⟨fun i => (hU i).unit.le,?_⟩
  let S : Finset (Base L P) := univ.image fun i => .inl (i,D.e)
  have hS : S ⊆ data := by
    intro b hb
    obtain ⟨i,-,rfl⟩ := mem_image.mp hb
    simp
  have cS : #S = 4 := by
    unfold S
    rw [card_image_of_injective _ fun i j e => (Prod.mk.inj (Sum.inl_injective e)).1]
    rfl
  have r : mu X ι data ≤ X.F (univ.image U ∪ at' ι (data \ S)) := by
    apply Space.rank_le
    apply at_cl
    intro b hb
    obtain ⟨⟨i,k⟩,rfl⟩ := mem_data.mp hb
    refine (h.joint_row (hU i) D.e k).mono (insert_subset (by simp) ?_)
    refine (image_subset_image ?_).trans subset_union_right
    intro b hb
    obtain ⟨hb,hr⟩ := mem_erase.mp hb
    obtain ⟨k,rfl⟩ := mem_row.mp hr
    simp only [S,mem_sdiff,mem_data,mem_image,mem_univ,true_and,not_exists]
    refine ⟨⟨_,rfl⟩,fun j e => hb ?_⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Sum.inl_injective e)
    rfl
  have r1 := X.join (univ.image U) (at' ι (data \ S))
  have r2 := h.mu_union (S:=S) (T:=data \ S) disjoint_sdiff
  rw [union_sdiff_of_subset hS,h.mu_eq S,cS] at r2
  unfold mu at *
  push_cast at r2
  linarith

end
end RateCut.Force.Rules
