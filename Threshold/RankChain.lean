import Threshold.RankConclusion

/-! Acyclic sets in an information graph. In the missing-set convention,
    each new message must miss all its predecessors. -/
namespace RateCut.Graph
open Block
open scoped Classical
noncomputable section

inductive Ordered (G : Graph) : Set G.D → Prop
  | empty : Ordered G ∅
  | add {S : Set G.D} (i : G.D) (h : S ⊆ G.miss i) (p : Ordered G S) :
      Ordered G (insert i S)

def HasOrder (G : Graph) (n : ℕ) := ∃ S : Set G.D, G.Ordered S ∧ S.ncard = n
def FullOrder (G : Graph) (n : ℕ) := ∀ i, ∃ S : Set G.D, G.Ordered S ∧ S.ncard = n ∧ i ∈ S
def Maximum (G : Graph) (n : ℕ) := G.HasOrder n ∧ ∀ S, G.Ordered S → S.ncard ≤ n
def PMlow (G : Graph) (q : ℝ) := ∀ (r : ℝ) (b : Box G.D r), b.Meets G.board.game → q ≤ r

variable {G H : Graph} {S : Set G.D} {n : ℕ} {r : ℝ}

theorem Ordered.rank (p : G.Ordered S) (b : Box G.D r) (hb : b.Meets G.board.game) :
    b.g S = S.ncard := by
  induction p with
  | empty => simp [b.zero]
  | @add S i h _ ih =>
    have hi : i ∉ S := fun hit => G.loop i (h hit)
    rw [b.lower (hb i _ (G.loop i) rfl) h,ih,Set.ncard_insert_of_notMem hi,Nat.cast_add,
      Nat.cast_one]

theorem Ordered.cap (p : G.Ordered S) {K : Type} [Field K] (hr : Frames3.LinearAt G K r) :
    (S.ncard:ℝ) ≤ r := by
  obtain ⟨b,hb,_⟩ := Block.limit _ (Block.fixed_iff.mpr hr)
  rw [← p.rank b hb]
  exact b.cap _

theorem Ordered.valid (p : G.Ordered S) {A B : Type} {F : (G.D → A) → B}
    (hf : Valid G.board.game F) {x y} (e : F x = F y) (h : Apart S x y) : x = y := by
  induction p with
  | empty => exact funext fun j => h j (by simp)
  | @add S i hs _ ih =>
    have hi : x i = y i := validAt hf (G.loop i) rfl e
      (fun j hj => h j (fun hjs => hj (Set.insert_subset_insert hs hjs)))
    apply ih
    intro j hj
    by_cases ht : j = i
    · exact ht.symm ▸ hi
    exact h j (by simp [ht,hj])

theorem Ordered.image (p : G.Ordered S) (u : G.D → H.D)
    (h : ∀ i, u '' G.miss i ⊆ H.miss (u i)) : H.Ordered (u '' S) := by
  induction p with
  | empty => rw [Set.image_empty]; exact .empty
  | add i hi _ ih =>
    rw [Set.image_insert_eq]
    exact .add _ ((Set.image_mono hi).trans (h i)) ih

theorem Ordered.next (p : G.Ordered S) :
    G.plus.Ordered (insert none (some '' S)) ∧
    (insert none (some '' S)).ncard = S.ncard+1 := by
  have hp := p.image (H:=G.plus) some (fun _ => Set.subset_insert ..)
  refine ⟨.add _ ?_ hp,?_⟩
  · rintro _ ⟨i,_,rfl⟩
    exact Option.some_ne_none _
  rw [Set.ncard_insert_of_notMem (by simp),Set.ncard_image_of_injective _ (Option.some_injective _)]

theorem FullOrder.frame (p : G.FullOrder n) : Framed G.board.game n := by
  intro i
  obtain ⟨A,h,ha,hi⟩ := p i
  exact ⟨A,hi,ha,fun hf => fun {_ _} e hh => h.valid hf e hh⟩

theorem FullOrder.shift (p : G.FullOrder n) (hn : Nonempty G.D) (j : ℕ) :
    (G.shift j).FullOrder (n+j) := by
  induction j with
  | zero => exact p
  | succ j ih =>
    rw [show G.shift (j+1) = (G.shift j).plus from Function.iterate_succ_apply' ..]
    rintro (_|i)
    · obtain ⟨i⟩ := G.shift_ne hn j
      obtain ⟨A,h,ha,_⟩ := ih i
      exact ⟨_,h.next.1,h.next.2.trans (by omega),.inl rfl⟩
    obtain ⟨A,h,ha,hi⟩ := ih i
    exact ⟨_,h.next.1,h.next.2.trans (by omega),.inr (Set.mem_image_of_mem _ hi)⟩

theorem HasOrder.shift (p : G.HasOrder n) (j : ℕ) :
    (G.shift j).HasOrder (n+j) := by
  induction j with
  | zero => exact p
  | succ j ih =>
    rw [show G.shift (j+1) = (G.shift j).plus from Function.iterate_succ_apply' ..]
    obtain ⟨A,h,ha⟩ := ih
    exact ⟨_,h.next.1,h.next.2.trans (by omega)⟩

theorem HasOrder.pm (p : G.HasOrder n) : G.PMlow n := by
  obtain ⟨S,h,hs⟩ := p
  intro r b hb
  rw [← hs,← h.rank b hb]
  exact b.cap _

end
end RateCut.Graph
