import Programs.Common

/-! One infinite space of observations in which every triple with vanishing conditional mutual
    informations has a common observation. After this file only polymatroid axioms are used. -/

namespace RateCut.Force
open Finset Function
open scoped Classical
noncomputable section

/-- A rank function on finite sets of observations, closed under common observations. -/
structure Space where
  F : Finset ℕ → ℝ
  empty : F ∅ = 0
  mono : ∀ {A B}, A ⊆ B → F A ≤ F B
  sub : ∀ A B, F (A ∪ B) + F (A ∩ B) ≤ F A + F B
  common : ∀ A B C : Finset ℕ,
    F (A ∪ B) + F (A ∪ C) ≤ F A + F (A ∪ (B ∪ C)) →
    F (A ∪ B) + F (B ∪ C) ≤ F B + F (A ∪ (B ∪ C)) →
    F (A ∪ C) + F (B ∪ C) ≤ F C + F (A ∪ (B ∪ C)) →
    ∃ w, F (insert w A) = F A ∧ F (insert w B) = F B ∧ F (insert w C) = F C ∧
      F {w} = F A + F B - F (A ∪ B)

/-- The restriction to the first `n` observations is a limit of regular families. -/
def On (n : ℕ) (f : Set ℕ → ℝ) : Prop := Lim fun S : Set (Fin n) => f (Fin.val '' S)

abbrev below (n : ℕ) : Set ℕ := Set.Iio n

lemma pull_below {n : ℕ} {S : Set ℕ} (h : S ⊆ below n) :
    Fin.val '' {i : Fin n | i.val ∈ S} = S := by
  ext x
  simp only [Set.mem_image,Set.mem_ofPred_eq]
  exact ⟨fun ⟨i,hi,he⟩ => he ▸ hi,fun hx => ⟨⟨x,h hx⟩,hx,rfl⟩⟩

variable {n : ℕ} {f : Set ℕ → ℝ}

/-- Three sets that satisfy the hypothesis of the common observation. -/
def Ready (f : Set ℕ → ℝ) (A B C : Set ℕ) : Prop :=
  f (A ∪ B) + f (A ∪ C) ≤ f A + f (A ∪ (B ∪ C)) ∧
  f (A ∪ B) + f (B ∪ C) ≤ f B + f (A ∪ (B ∪ C)) ∧
  f (A ∪ C) + f (B ∪ C) ≤ f C + f (A ∪ (B ∪ C))

def Meets (f : Set ℕ → ℝ) (w : ℕ) (A B C : Set ℕ) : Prop :=
  f (insert w A) = f A ∧ f (insert w B) = f B ∧ f (insert w C) = f C ∧
    f {w} = f A + f B - f (A ∪ B)

/-- Add the observation number `n`. -/
lemma On.extend (h : On n f) {A B C : Set ℕ} (hA : A ⊆ below n) (hB : B ⊆ below n)
    (hC : C ⊆ below n) (r : Ready f A B C) :
    ∃ g, On (n+1) g ∧ (∀ S ⊆ below n, g S = f S) ∧ Meets g n A B C := by
  let p (S : Set ℕ) : Set (Fin n) := {i | i.val ∈ S}
  have hp {S : Set ℕ} (hS : S ⊆ below n) : Fin.val '' p S = S := pull_below hS
  have hu (S T : Set ℕ) : p S ∪ p T = p (S ∪ T) := rfl
  obtain ⟨g,hg,old,eA,eB,eC,ew⟩ := Lim.common (A:=p A) (B:=p B) (C:=p C) h
    (by simpa only [hu,hp hA,hp hB,hp hC,hp (Set.union_subset hA hB),
      hp (Set.union_subset hA hC),hp (Set.union_subset hA (Set.union_subset hB hC))] using r.1)
    (by simpa only [hu,hp hA,hp hB,hp hC,hp (Set.union_subset hA hB),
      hp (Set.union_subset hB hC),hp (Set.union_subset hA (Set.union_subset hB hC))] using r.2.1)
    (by simpa only [hu,hp hA,hp hB,hp hC,hp (Set.union_subset hA hC),
      hp (Set.union_subset hB hC),hp (Set.union_subset hA (Set.union_subset hB hC))] using r.2.2)
  let code : Option (Fin n) → ℕ := fun o => o.elim n Fin.val
  let g' (S : Set ℕ) := g {o | code o ∈ S}
  have hs {S : Set ℕ} (hS : S ⊆ below n) : {o | code o ∈ S} = some '' p S := by
    ext o
    cases o with
    | none => simpa [code] using fun hn => lt_irrefl n (hS hn)
    | some i => simp [code,p]
  have hi {S : Set ℕ} (hS : S ⊆ below n) : {o | code o ∈ insert n S} = insert none (some '' p S) := by
    ext o
    cases o with
    | none => simp [code]
    | some i => simp [code,p,i.isLt.ne]
  have old' : ∀ S ⊆ below n, g' S = f S := fun S hS => by
    simp only [g',hs hS,old,hp hS]
  refine ⟨g',?_,old',?_,?_,?_,?_⟩
  · have hc := hg.comap (finSuccEquivLast (n:=n))
    refine Eq.mp (congrArg Lim ?_) hc
    funext S
    simp only [g']
    congr 1
    ext o
    simp only [Set.mem_image,Set.mem_ofPred_eq]
    have key (i : Fin (n+1)) : code (finSuccEquivLast i) = i.val := by
      refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [code]
    constructor
    · rintro ⟨i,hi,rfl⟩
      exact ⟨i,hi,(key i).symm⟩
    rintro ⟨i,hi,he⟩
    refine ⟨i,hi,?_⟩
    have := key (finSuccEquivLast.symm o)
    rw [Equiv.apply_symm_apply] at this
    rw [show i = finSuccEquivLast.symm o from Fin.ext (he.trans this),Equiv.apply_symm_apply]
  · rw [old' A hA]
    simp only [g',hi hA,eA,hp hA]
  · rw [old' B hB]
    simp only [g',hi hB,eB,hp hB]
  · rw [old' C hC]
    simp only [g',hi hC,eC,hp hC]
  rw [old' A hA,old' B hB,old' _ (Set.union_subset hA hB)]
  have h0 := hi (Set.empty_subset (below n))
  have h1 : p ∅ = ∅ := rfl
  rw [h1,Set.image_empty,insert_empty_eq,insert_empty_eq] at h0
  simp only [g',h0,ew,hu,hp hA,hp hB,hp (Set.union_subset hA hB)]

/-- The triple treated at stage `n`. -/
def task (n : ℕ) : Finset ℕ × Finset ℕ × Finset ℕ :=
  ((Encodable.decode n.unpair.1 : Option (Finset ℕ × Finset ℕ × Finset ℕ))).getD (∅,∅,∅)

lemma task_eq (A B C : Finset ℕ) (j : ℕ) :
    task (Nat.pair (Encodable.encode (A,B,C)) j) = (A,B,C) := by
  unfold task
  rw [Nat.unpair_pair]
  exact (congrArg (fun o => Option.getD o _) (Encodable.encodek (A,B,C))).trans rfl

/-- A stage that contains a given finite set. -/
def top (S : Finset ℕ) : ℕ := S.sup id + 1

lemma top_spec (n : ℕ) (S : Finset ℕ) {k : ℕ} (hk : top S ≤ k) : (↑S : Set ℕ) ⊆ below (n+k) := by
  intro x hx
  have h : x ≤ S.sup id := le_sup (f:=id) hx
  unfold top at hk
  simp only [below,Set.mem_Iio]
  omega

def Handled (n : ℕ) (f g : Set ℕ → ℝ) : Prop :=
  let t := task n
  ↑t.1 ⊆ below n → ↑t.2.1 ⊆ below n → ↑t.2.2 ⊆ below n →
    Ready f t.1 t.2.1 t.2.2 → Meets g n t.1 t.2.1 t.2.2

lemma On.step (h : On n f) :
    ∃ g, On (n+1) g ∧ (∀ S ⊆ below n, g S = f S) ∧ Handled n f g := by
  by_cases c : ↑(task n).1 ⊆ below n ∧ ↑(task n).2.1 ⊆ below n ∧ ↑(task n).2.2 ⊆ below n ∧
      Ready f (task n).1 (task n).2.1 (task n).2.2
  · obtain ⟨g,h1,h2,h3⟩ := h.extend c.1 c.2.1 c.2.2.1 c.2.2.2
    exact ⟨g,h1,h2,fun _ _ _ _ => h3⟩
  obtain ⟨g,h1,h2,-⟩ := h.extend (Set.empty_subset _) (Set.empty_subset _) (Set.empty_subset _)
    (show Ready f ∅ ∅ ∅ by simp [Ready])
  exact ⟨g,h1,h2,fun a b d e => absurd ⟨a,b,d,e⟩ c⟩

/-- The sequence of extensions. -/
def tower (h : On n f) : ∀ k, {g : Set ℕ → ℝ // On (n+k) g}
  | 0 => ⟨f,h⟩
  | k+1 => ⟨(tower h k).2.step.choose,(tower h k).2.step.choose_spec.1⟩

lemma tower_succ (h : On n f) (k : ℕ) :
    (∀ S ⊆ below (n+k), (tower h (k+1)).1 S = (tower h k).1 S) ∧
      Handled (n+k) (tower h k).1 (tower h (k+1)).1 :=
  (tower h k).2.step.choose_spec.2

lemma tower_le (h : On n f) {k l : ℕ} (hkl : k ≤ l) {S : Set ℕ} (hS : S ⊆ below (n+k)) :
    (tower h l).1 S = (tower h k).1 S := by
  induction l, hkl using Nat.le_induction with
  | base => rfl
  | succ l hl ih =>
    rw [(tower_succ h l).1 S (hS.trans (Set.Iio_subset_Iio (by omega))),ih]

/-- The rank function on all finite sets. -/
def whole (h : On n f) (S : Finset ℕ) : ℝ := (tower h (top S)).1 S

lemma whole_eq (h : On n f) {S : Finset ℕ} {k : ℕ} (hS : (↑S:Set ℕ) ⊆ below (n+k)) :
    whole h S = (tower h k).1 S := by
  unfold whole
  rw [← tower_le h (le_max_left (top S) k) (top_spec n S le_rfl),
    ← tower_le h (le_max_right (top S) k) hS]

lemma part {S T : Finset ℕ} {k : ℕ} (h : S ⊆ T) (hT : (↑T:Set ℕ) ⊆ below k) :
    (↑S:Set ℕ) ⊆ below k := (coe_subset.mpr h).trans hT

lemma tower_pull (h : On n f) (k : ℕ) {S : Set ℕ} (hS : S ⊆ below (n+k)) :
    (tower h k).1 S = (fun S : Set (Fin (n+k)) => (tower h k).1 (Fin.val '' S)) {i | i.val ∈ S} := by
  simp only [pull_below hS]

lemma whole_empty (h : On n f) : whole h ∅ = 0 := by
  have h0 : (↑(∅:Finset ℕ):Set ℕ) ⊆ below (n+0) := by simp
  rw [whole_eq h h0,tower_pull h 0 h0]
  convert (tower h 0).2.empty using 2
  simp

lemma whole_mono (h : On n f) {A B : Finset ℕ} (hab : A ⊆ B) : whole h A ≤ whole h B := by
  have hB := top_spec n B le_rfl
  have hA := part hab hB
  rw [whole_eq h hA,whole_eq h hB,tower_pull h _ hA,tower_pull h _ hB]
  exact (tower h (top B)).2.mono fun i hi => hab hi

lemma whole_sub (h : On n f) (A B : Finset ℕ) :
    whole h (A ∪ B) + whole h (A ∩ B) ≤ whole h A + whole h B := by
  have hu := top_spec n (A ∪ B) le_rfl
  have hA := part subset_union_left hu
  have hB := part subset_union_right hu
  have hi := part inter_subset_left hA (S:=A ∩ B)
  rw [whole_eq h hA,whole_eq h hB,whole_eq h hu,whole_eq h hi,
    tower_pull h _ hA,tower_pull h _ hB,tower_pull h _ hu,tower_pull h _ hi]
  convert (tower h (top (A ∪ B))).2.sub {i | i.val ∈ (↑A:Set ℕ)} {i | i.val ∈ (↑B:Set ℕ)} using 3
  · ext i; simp
  ext i; simp

lemma whole_common (h : On n f) (A B C : Finset ℕ)
    (ha : whole h (A ∪ B) + whole h (A ∪ C) ≤ whole h A + whole h (A ∪ (B ∪ C)))
    (hb : whole h (A ∪ B) + whole h (B ∪ C) ≤ whole h B + whole h (A ∪ (B ∪ C)))
    (hc : whole h (A ∪ C) + whole h (B ∪ C) ≤ whole h C + whole h (A ∪ (B ∪ C))) :
    ∃ w, whole h (insert w A) = whole h A ∧ whole h (insert w B) = whole h B ∧
      whole h (insert w C) = whole h C ∧ whole h {w} = whole h A + whole h B - whole h (A ∪ B) := by
  obtain ⟨k,hk⟩ : ∃ k, Nat.pair (Encodable.encode (A,B,C)) (top (A ∪ (B ∪ C)) + n) = n+k :=
    ⟨_,(Nat.add_sub_of_le ((Nat.le_add_left _ _).trans (Nat.right_le_pair _ _))).symm⟩
  have hj := Nat.right_le_pair (Encodable.encode (A,B,C)) (top (A ∪ (B ∪ C)) + n)
  have ht := task_eq A B C (top (A ∪ (B ∪ C)) + n)
  rw [hk] at hj ht
  have all : (↑(A ∪ (B ∪ C)):Set ℕ) ⊆ below (n+k) := top_spec n _ (by omega)
  have hbc : (↑(B ∪ C):Set ℕ) ⊆ below (n+k) := part subset_union_right all
  have hA : (↑A:Set ℕ) ⊆ below (n+k) := part subset_union_left all
  have hB : (↑B:Set ℕ) ⊆ below (n+k) := part subset_union_left hbc
  have hC : (↑C:Set ℕ) ⊆ below (n+k) := part subset_union_right hbc
  have hab : (↑(A ∪ B):Set ℕ) ⊆ below (n+k) := by
    rw [coe_union]; exact Set.union_subset hA hB
  have hac : (↑(A ∪ C):Set ℕ) ⊆ below (n+k) := by
    rw [coe_union]; exact Set.union_subset hA hC
  have hd := (tower_succ h k).2
  unfold Handled at hd
  rw [ht] at hd
  rw [whole_eq h hab,whole_eq h hac,whole_eq h hA,whole_eq h all] at ha
  rw [whole_eq h hab,whole_eq h hbc,whole_eq h hB,whole_eq h all] at hb
  rw [whole_eq h hac,whole_eq h hbc,whole_eq h hC,whole_eq h all] at hc
  simp only [coe_union] at ha hb hc
  obtain ⟨m1,m2,m3,m4⟩ := hd hA hB hC ⟨ha,hb,hc⟩
  have up {S : Finset ℕ} (hS : (↑S:Set ℕ) ⊆ below (n+k)) : (↑S:Set ℕ) ⊆ below (n+(k+1)) :=
    hS.trans (Set.Iio_subset_Iio (by omega))
  have ins {S : Finset ℕ} (hS : (↑S:Set ℕ) ⊆ below (n+k)) :
      (↑(insert (n+k) S):Set ℕ) ⊆ below (n+(k+1)) := by
    rw [coe_insert]
    exact Set.insert_subset (by simp [below]) (up hS)
  have hw : (↑({n+k}:Finset ℕ):Set ℕ) ⊆ below (n+(k+1)) := by simp [below]
  refine ⟨n+k,?_,?_,?_,?_⟩
  · rw [whole_eq h (ins hA),whole_eq h (up hA),coe_insert]; exact m1
  · rw [whole_eq h (ins hB),whole_eq h (up hB),coe_insert]; exact m2
  · rw [whole_eq h (ins hC),whole_eq h (up hC),coe_insert]; exact m3
  rw [whole_eq h hw,whole_eq h (up hA),whole_eq h (up hB),whole_eq h (up hab),coe_union,
    coe_singleton]
  exact m4

/-- Every finite stage embeds in one closed space. -/
theorem saturate (h : On n f) :
    ∃ X : Space, ∀ S : Finset ℕ, ↑S ⊆ below n → X.F S = f S :=
  ⟨⟨whole h,whole_empty h,whole_mono h,whole_sub h,whole_common h⟩,
    fun _ hS => whole_eq h (k:=0) hS⟩

end
end RateCut.Force
