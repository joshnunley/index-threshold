import Threshold.RateInterior

/-! Translating arbitrary real comparisons by adding isolated messages to a graph. -/

namespace RateCut
open Finset Function
open scoped Classical
noncomputable section

namespace Graph
variable (G : Graph) {r : ℝ}

def extra : Option G.D → Set (Option G.D)
  | none => {j | j ≠ none}
  | some i => insert none (some '' G.miss i)

def plus : Graph where
  D := Option G.D
  miss := G.extra
  loop := by rintro (_|i); simp [extra]; simp [extra,G.loop i]

lemma more_eq : single G.extra = G.board.More := by
  let B := G.board
  funext p S
  apply propext
  constructor
  · rintro (rfl : S = G.extra p)
    cases p with
    | none => exact Board.More.alone
    | some i => exact Board.More.old (G:=G.board) i (G.miss i) (G.loop i) rfl
  intro h
  have hm : ∀ (p : Option B.D) (S : Set (Option B.D)), B.More p S → single G.extra p S := by
    intro i T h
    cases h with
    | alone => rfl
    | old j J _ hg =>
      change J = G.miss j at hg
      subst J; rfl
  exact hm p S h

theorem plus_iff : G.plus.atMost r ↔ G.atMost (r-1) := by
  change Broadcast (single G.extra) r ↔ _
  rw [more_eq]
  constructor
  · intro p
    have hn : 0 ≤ r-1 := by
      obtain ⟨L⟩ := p.possible.limit
      have ht := L.box.cap {none}
      rw [L.meets.one G.board.isolate.ok] at ht
      linarith
    apply G.board.isolate_down hn
    rwa [sub_add_cancel]
  intro p
  have h := G.board.isolate_up (r:=r-1) p
  rw [sub_add_cancel] at h
  exact h

def shift (j : ℕ) : Graph := plus^[j] G

theorem shift_iff (j : ℕ) : (G.shift j).atMost r ↔ G.atMost (r-j) := by
  induction j generalizing r with
  | zero => simp [shift]
  | succ j ih =>
    rw [show G.shift (j+1) = (G.shift j).plus from Function.iterate_succ_apply' ..,
      plus_iff,ih,Nat.cast_succ,show r-1-j=r-(j+1) by ring]

end Graph

end
end RateCut
