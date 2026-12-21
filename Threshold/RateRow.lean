import Threshold.RateRoof

/-! Every receiver at a primary position can recover its symbols. -/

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

def slot (F : Frames G a) (i : G.D) (t : Bool) := if t then F.alt i else i

lemma slot_mem (F : Frames G a) (i : G.D) (t : Bool) :
    slot F i t ∈ F.space i := by cases t; exact F.self i; exact F.other i

def col : Site G.D n → Set (Axis G.D n)
  | top j => R.mark j
  | tip => pair n (n-1)
  | row i t j => block (slot F i t) n j.val

lemma row_route (i : G.D) (t : Bool) (j : Fin (n+1)) :
    Route G (miss G n) R.col (row i t j) := by
  by_cases h : j = Fin.last n
  · subst j
    cases t with
    | false =>
      have hm : miss G n (row i false (Fin.last n)) = src '' G.miss i := by simp [miss]
      have hf : Forces G (insert i (G.miss i)) {i} := by
        rintro A B H hh x y he ha p hp
        rw [Set.mem_singleton_iff.mp hp]
        exact validAt hh (G.loop i) rfl he ha
      refine ⟨?_,_,_,hf,?_,block_within (Set.mem_singleton _) _ _⟩
      · rw [hm]
        rintro _ ⟨k,hk,rfl⟩
        exact block_sep (show i ≠ k by rintro rfl; exact G.loop i hk)
      rw [hm]
      rintro _ (rfl|⟨k,hk,rfl⟩)
      · exact block_within (.inl rfl) _ _
      exact block_within (.inr hk) _ _
    | true =>
      have hm : miss G n (row i true (Fin.last n)) = {src i} := by simp [miss]
      refine ⟨?_,_,_,F.decode i,?_,block_within (F.other i) _ _⟩
      · rw [hm]
        rintro _ rfl
        exact block_sep (F.diff i)
      rw [hm]
      rintro _ (rfl|rfl)
      · exact block_within (F.other i) _ _
      exact block_within (F.self i) _ _
  have hm : miss G n (row i t j) = ∅ := by simp [miss,h]
  refine ⟨by simp [hm],_,_,F.decode i,?_,block_within (slot_mem F i t) _ _⟩
  rw [hm]
  rintro _ (rfl|h0)
  · exact block_within (slot_mem F i t) _ _
  cases h0

def layout (hn : 0 < n) : Layout G (miss G n) n where
  col := R.col
  width := by
    intro p
    cases p with
    | top j => exact R.width _
    | tip => exact pair_card (by omega)
    | row i t j => exact block_card _ _ _
  route := by
    intro p
    cases p with
    | row i t j => exact R.row_route i t j
    | top j =>
      refine ⟨by simp [miss],_,_,F.decode R.root,?_,R.loc _⟩
      simp only [miss]
      rintro _ (rfl|h)
      · exact R.loc _
      cases h
    | tip =>
      refine ⟨?_,_,_,F.decode R.root,?_,pair_within _ _ _⟩
      · simp only [miss]
        rintro _ rfl
        exact R.finish
      simp only [miss]
      rintro _ (rfl|rfl)
      · exact pair_within _ _ _
      exact R.loc _

end Roof
end Site
end Fraction

end
end RateCut
