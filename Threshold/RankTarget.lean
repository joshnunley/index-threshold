import Threshold.RankAcyclic

/-! Start both branches at the same compressed directed graph D. -/
namespace RateCut.Graph
open Block Fraction
open scoped Classical
noncomputable section

variable {G : Graph} {u v : ℕ} {K : Type} [Field K] {δ : ℝ}

lemma rem_shift (hz : Goal.rem u v ≠ 0) :
    (Goal.rem u v:ℝ)+2 = 3+((Goal.rem u v-1:ℕ):ℝ) := by
  exact_mod_cast (show Goal.rem u v + 2 = 3+(Goal.rem u v-1) by omega)

lemma rem_frame (hn : Nonempty G.D) (ho : G.FullOrder 3) (hz : Goal.rem u v ≠ 0) :
    Framed (G.shift (Goal.rem u v-1)).board.game (Goal.rem u v+2) := by
  have h := (ho.shift hn (Goal.rem u v-1)).frame
  rwa [show 3+(Goal.rem u v-1)=Goal.rem u v+2 by omega] at h

theorem direct_iff (hn : Nonempty G.D) (ho : G.FullOrder 3)
    (h : 2*(v+1) < u) (hc : u.Coprime (v+1)) :
    (G.directAbove u v hc).atMost (Goal.value u v) ↔ G.atMost 3 := by
  unfold directAbove
  split
  · rename_i hz
    rw [shift_iff,Goal.integer h hz,add_sub_cancel_right]
  rename_i hz
  rw [shift_iff,Goal.interior h,add_sub_cancel_right]
  have hi := Goal.small u v
  have hf := rem_frame hn ho hz
  have he : (G.shift (Goal.rem u v-1)).atMost (Goal.rem u v+2:ℝ) ↔ G.atMost 3 := by
    rw [shift_iff,rem_shift hz,add_sub_cancel_right]
  exact (Iff.intro (Site.down (by omega) (G.shift_ne hn _)) (Site.up (by omega)
    (G.shift_ne hn _) hf)).trans he

theorem direct_upper (hn : Nonempty G.D) (ho : G.FullOrder 3)
    (h : 2*(v+1) < u) (hc : u.Coprime (v+1)) (hd : 0 ≤ δ)
    (p : Rate G.board.game K (3+δ)) :
    Rate (G.directAbove u v hc).board.game K (Goal.value u v+δ) := by
  unfold directAbove
  by_cases hz : Goal.rem u v = 0
  · rw [dite_eq_left hz,Goal.integer h hz,add_right_comm]
    exact G.raise_shift _ p
  rw [dite_eq_right hz,Goal.interior h,add_right_comm]
  apply raise_shift
  have hi := Goal.small u v
  apply Site.linear_up (by omega) (G.shift_ne hn _) (rem_frame hn ho hz) hd
  rw [rem_shift hz,add_right_comm]
  exact G.raise_shift _ p

theorem direct_down {Ω : Type 1} {κ : Ω → Type} [∀ a, Field (κ a)]
    (hn : Nonempty G.D) (h : 2*(v+1) < u) (hc : u.Coprime (v+1))
    (p : Family κ (G.directAbove u v hc).board.game (Goal.value u v)) :
    Family κ G.board.game 3 := by
  unfold directAbove at p
  by_cases hz : Goal.rem u v = 0
  · rw [dite_eq_left hz,Goal.integer h hz] at p
    exact G.extract_shift _ (by norm_num) p
  rw [dite_eq_right hz,Goal.interior h] at p
  have hp := Graph.extract_shift _ _ (by unfold rate; positivity) p
  have hi := Goal.small u v
  have ht := Site.extract_fraction (a:=Goal.rem u v) (n:=v) (by omega)
    (G.shift_ne hn _) hp
  rw [rem_shift hz] at ht
  exact G.extract_shift _ (by norm_num) ht

end
end RateCut.Graph
