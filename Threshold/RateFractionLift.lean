import Threshold.RateRow

/-! Every cap has a small support in one frame. Composition gives the upper bound. -/

namespace RateCut
open Finset Function
open scoped Classical
noncomputable section

namespace Fraction
variable {a b c d x y z n : ℕ} {V W : Type} {r : ℝ}

namespace Site
variable {G : Graph} {F : Frames G a}

namespace Roof
variable (R : Roof F n)

lemma sheltered (hn : 0 < n) :
    Sheltered (scheme G n) F (R.layout hn).col := by
  intro k
  change Tag G.D n at k
  change ∃ (i : G.D) (A : Set (Axis G.D n)), A.ncard ≤ n+1+1 ∧ Within A (F.space i) ∧
    ∀ p ∈ list k, R.col p ⊆ A
  cases k with
  | roof j =>
    refine ⟨R.root,_,R.bound j,?_,?_⟩
    · rintro i (h|h)
      · exact R.loc _ _ h
      exact R.loc _ _ h
    rintro _ (rfl|rfl)
    · exact Set.subset_union_left
    exact Set.subset_union_right
  | link i t j =>
    let w := slot F i t
    let A : Set (Axis G.D n) := insert (Sum.inr w) (pair n j.val)
    refine ⟨i,A,?_,?_,?_⟩
    · unfold A
      rw [Set.ncard_insert_of_notMem (pair_out w n j.val),pair_card j.isLt]
    · intro k hk
      obtain rfl : k = w := by simpa [A] using hk
      exact slot_mem F i t
    simp only [list,Set.mem_union,Set.mem_insert_iff,Set.mem_singleton_iff,Set.mem_ofPred_eq]
    rintro p ((rfl|rfl)|⟨h,rfl⟩|⟨h,rfl⟩)
    · exact Set.insert_subset_insert Set.subset_union_left
    · exact Set.insert_subset_insert Set.subset_union_right
    · rw [col,R.start,← h]
      exact Set.subset_insert ..
    rw [col,show n-1=j.val by omega]
    exact Set.subset_insert ..

end Roof

theorem up {P : Cap a (n+1) 1} (hn : 0 < n) (h : Nonempty G.D)
    (hf : Framed (single G.miss) (a+2)) (p : G.atMost (a+2:ℝ)) :
    (fraction G n P).atMost (rate a (n+1)) := by
  obtain ⟨F⟩ := frames hf
  obtain ⟨R⟩ := roof F hn h
  obtain ⟨L⟩ := arrange P (H:=scheme G n) (R.layout hn) (R.sheltered hn)
  exact Layout.up (H:=fraction G n P) L p

end Site
end Fraction

end
end RateCut
