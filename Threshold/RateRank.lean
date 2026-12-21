import Threshold.RateSlice

/-! The dual rank representation for receiver increments. No entropy-cone duality assumption. -/

namespace RateCut
open Finset Function
open scoped Classical
noncomputable section

/-- A polymatroid with all singletons bounded by one and total at most r. -/
structure Box (I : Type) (r : ℝ) where
  g : Set I → ℝ
  zero : g ∅ = 0
  mono : ∀ {A B}, A ⊆ B → g A ≤ g B
  sub : ∀ A B, g (A ∪ B) + g (A ∩ B) ≤ g A + g B
  add : ∀ i A, g (insert i A) ≤ g A + 1
  bound : g Set.univ ≤ r

variable {I : Type} {G : Game I} {r : ℝ}

namespace Box
variable (f : Box I r)

lemma cap (A : Set I) : f.g A ≤ r := (f.mono (Set.subset_univ _)).trans f.bound
lemma one (i : I) : f.g {i} ≤ 1 := by simpa [f.zero] using f.add i ∅
lemma pos (A : Set I) : 0 ≤ f.g A := f.zero ▸ f.mono (Set.empty_subset A)
lemma merge (A B : Set I) {U T : Set I} (hu : U ⊆ A ∪ B) (ht : T ⊆ A ∩ B) :
    f.g U + f.g T ≤ f.g A + f.g B :=
  (add_le_add (f.mono hu) (f.mono ht)).trans (f.sub A B)
lemma span {A B C : Set I} (h : f.g (A ∪ B) ≤ f.g A) :
    f.g (A ∪ B ∪ C) = f.g (A ∪ C) := by
  have hu := f.sub (A ∪ B) (A ∪ C)
  rw [show A ∪ B ∪ (A ∪ C) = A ∪ B ∪ C by grind] at hu
  have hl := f.mono (show A ⊆ (A ∪ B) ∩ (A ∪ C) by grind)
  exact le_antisymm (by linarith) (f.mono (by grind))

def Meets (G : Game I) := ∀ i J, i ∉ J → G i J → f.g (insert i J) = f.g J + 1
end Box

namespace Limit
variable [Fintype I] (L : Limit G r)

def rank (A : Set I) := (A.ncard:ℝ) + L.h Aᶜ - L.h Set.univ

lemma step (i : I) (A : Set I) : L.rank A ≤ L.rank (insert i A) := by
  by_cases hi : i ∈ A
  · rw [Set.insert_eq_of_mem hi]
  have h := L.unit i (insert i A)ᶜ
  rw [show insert i ((insert i A)ᶜ) = Aᶜ by grind] at h
  unfold rank
  rw [Set.ncard_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
  linarith

lemma grow (A B : Set I) : L.rank A ≤ L.rank (A ∪ B) := by
  induction B,Set.toFinite B using Set.Finite.induction_on with
  | empty => simp
  | @insert i B _ _ ih =>
    rw [show A ∪ insert i B = insert i (A ∪ B) by grind]
    exact ih.trans (L.step i _)

def box : Box I r where
  g := L.rank
  zero := by simp [rank]
  mono := by
    intro A B hab
    simpa only [Set.union_eq_self_of_subset_left hab] using L.grow A B
  sub := by
    intro A B
    unfold rank
    rw [Set.compl_union,Set.compl_inter]
    have he := congrArg (fun n : ℕ => (n:ℝ)) (Set.ncard_union_add_ncard_inter A B)
    simp only [Nat.cast_add] at he
    linarith [L.sub Aᶜ Bᶜ]
  add := by
    intro i A
    by_cases hi : i ∈ A
    · rw [Set.insert_eq_of_mem hi]; linarith
    unfold rank
    rw [Set.ncard_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
    linarith [L.mono (Set.compl_subset_compl.mpr (Set.subset_insert i A))]
  bound := by
    simp only [rank,Set.ncard_univ,Nat.card_eq_fintype_card,Set.compl_univ,L.empty]
    linarith [L.dense]

lemma meets : L.box.Meets G := by
  intro i J hi hg
  change L.rank _ = L.rank _ + 1
  unfold rank
  rw [L.recovers hi hg,Set.ncard_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
  ring

end Limit

end
end RateCut
