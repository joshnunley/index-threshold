import Threshold.RankLayout
import Threshold.BlockCore

/-! Fieldwise upper bound for the particular directed graph used in the
    operational equivalence, including the case of varying coefficient fields. -/
namespace RateCut
open Block Fraction
open scoped Classical
noncomputable section

variable {K : Type} [Field K] {G : Board} {r δ : ℝ} {m b u v : ℕ}

theorem Graph.raise_shift (G : Graph) (j : ℕ) (p : Rate G.board.game K r) :
    Rate (G.shift j).board.game K (r+j) := by
  induction j with
  | zero => simpa [shift] using p
  | succ j ih =>
    rw [show G.shift (j+1) = (G.shift j).plus from Function.iterate_succ_apply' ..,
      Nat.cast_succ,← add_assoc]
    change Rate (single (G.shift j).extra) K _
    rw [Graph.more_eq]
    exact Board.linear_isolate ih

theorem Board.raise_integer (j : ℕ) (hb : 0 < b) (hd : 0 ≤ δ)
    (p : Rate G.game K ((m:ℝ)/b+δ)) :
    Rate (G.integer m b j).board.game K (3+j+b*δ) := by
  have hp := Board.linear_pad (Board.linear_core hb hd p) j
  rw [add_right_comm] at hp
  exact Board.linear_unicast hp (by push_cast; linarith [mul_nonneg (Nat.cast_nonneg b) hd])

theorem Board.raise_universal (hb : 0 < b) (h : 2*(v+1) < u) (hc : u.Coprime (v+1))
    (hd : 0 ≤ δ) (p : Rate G.game K ((m:ℝ)/b+δ)) :
    Rate (G.universal m b u v hc).board.game K (Goal.value u v+b*δ) := by
  unfold Board.universal
  by_cases hz : Goal.rem u v = 0
  · rw [dite_eq_left hz,Goal.integer h hz]
    exact Board.raise_integer _ hb hd p
  rw [dite_eq_right hz,Goal.interior h,add_right_comm]
  apply Graph.raise_shift
  have hi := Goal.small u v
  have hp := Board.raise_integer (Goal.rem u v-1) hb hd p
  rw [show 3+((Goal.rem u v-1:ℕ):ℝ) = (Goal.rem u v:ℝ)+2 by
    exact_mod_cast (show 3+(Goal.rem u v-1) = Goal.rem u v + 2 by omega)] at hp
  exact Site.linear_up (P:=penny (Nat.pos_of_ne_zero hz) hi (Goal.reduced hc)) (by omega)
    (G.integer_ne m b _) (G.integer_frame m b (Nat.pos_of_ne_zero hz)) (by positivity) hp

variable {Ω : Type 1} {κ : Ω → Type} [∀ a, Field (κ a)]

theorem Board.family_universal (G : Board) (m b : ℕ) (hb : 0 < b)
    (h : 2*(v+1) < u) (hc : u.Coprime (v+1)) :
    Family κ (G.universal m b u v hc).board.game (Goal.value u v) ↔
      Family κ G.game ((m:ℝ)/b) := by
  refine ⟨G.extract_universal m b hb h hc,?_⟩
  intro p ε he
  obtain ⟨a,ha⟩ := p (ε/b) (by positivity)
  have hp := Board.raise_universal hb h hc (by positivity) ha
  rw [mul_div_cancel₀ _ (by positivity : (b:ℝ) ≠ 0)] at hp
  exact ⟨a,hp⟩

end
end RateCut
