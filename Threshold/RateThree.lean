import Threshold.RateRepeat

/-! All nonnegative rational input thresholds reduce to the exact boundary at any integer at least three. -/

namespace RateCut
open Finset Function
open scoped Classical
noncomputable section

namespace Board
variable (G : Board) {r : ℝ}

theorem unicast_low (k : ℕ) (hn : Nonempty G.D) (p : (G.unicast k).atMost r) :
    (k+1:ℝ) ≤ r := by
  obtain ⟨i⟩ := hn
  change Broadcast (Clones.game G.game k) r at p
  obtain ⟨L⟩ := p.possible.limit
  have h := L.box.units_bound (S:=Clones.bundle {i}) (Clones.key i)
    (Clones.key_inj i) (fun a => Clones.key_bundle)
    (by
      intro a
      rw [Clones.row_set]
      exact L.meets _ _ (Clones.noLoop G.game (Clones.key i a)) rfl)
  have hm := L.box.mono (show ({Clones.anchor i} : Set (Clones.Pos G.D k)) ⊆
     Clones.bundle {i} by simp [Clones.anchor])
  rw [L.meets.one (Clones.full G.game k) _] at hm
  rw [Fintype.card_fin] at h
  linarith

lemma reduce_ne (n : ℕ) (hn : Nonempty G.D) : Nonempty (G.reduce n).D := by
  induction n using Nat.strong_induction_on generalizing G with
  | h n ih =>
    rw [reduce]
    split
    · exact hn
    exact ih _ (by omega) _ ⟨none⟩

def core (a b : ℕ) : Board := ((G.repeatGame b).pad 3).reduce a

lemma core_ne (a b : ℕ) : Nonempty (G.core a b).D :=
  ((G.repeatGame b).pad 3).reduce_ne a ⟨none⟩

theorem core_iff (a b : ℕ) (hb : 0 < b) :
    (G.core a b).atMost 3 ↔ G.atMost ((a:ℝ)/b) := by
  rw [core,reduce_iff]
  have h := (G.repeatGame b).pad_iff 3 (Nat.cast_nonneg (α:=ℝ) a)
  norm_num at h
  rw [h]
  have hm := repeat_iff (G:=G) (r:=(a:ℝ)/b) hb
  rwa [mul_div_cancel₀ _ (by positivity : (b:ℝ) ≠ 0)] at hm

/-- A graph determined by the old instance and three integer parameters. -/
def integer (a b n : ℕ) : Graph := ((G.core a b).pad n).unicast (n+2)

theorem integer_iff (a b n : ℕ) (hb : 0 < b) :
    (G.integer a b n).atMost (3+n:ℝ) ↔ G.atMost ((a:ℝ)/b) := by
  have h := ((G.core a b).pad n).unicast_iff (n+2)
  rw [show ((n+2:ℕ):ℝ)+1=3+n by push_cast; ring] at h
  exact h.trans (((G.core a b).pad_iff n (by norm_num : (0:ℝ) ≤ 3)).trans (G.core_iff a b hb))

lemma pad_ne (n : ℕ) (hne : Nonempty G.D) : Nonempty (G.pad n).D := by
  cases n with
  | zero => exact hne
  | succ n =>
    rw [show G.pad (n+1) = (G.pad n).isolate from Function.iterate_succ_apply' ..]
    exact ⟨none⟩

theorem integer_low (a b n : ℕ) (p : (G.integer a b n).atMost r) : 3+n ≤ r := by
  have h := ((G.core a b).pad n).unicast_low (n+2)
    ((G.core a b).pad_ne n (G.core_ne _ _)) p
  push_cast at h
  linarith

end Board

end
end RateCut
