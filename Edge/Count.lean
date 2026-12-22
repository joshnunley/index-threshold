import Edge.Filter

/-! The number of additional contractions for source threshold six.
    The tolerance need only be at least 1/(w+1). -/
namespace RateCut.Graph
open Frames3
open scoped Classical

def count (n v w : ℕ) : ℕ := Nat.log 2 (3*n*(v+1)*(w+1)) + 1

lemma count_bound (n v w : ℕ) :
    3*((1:ℝ)*n/2^(count n v w)) < 1/(((v+1:ℕ):ℝ)*((w+1:ℕ):ℝ)) := by
  have h : ((3*n*(v+1)*(w+1):ℕ):ℝ) < 2^(count n v w) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (show 1 < 2 by decide) (3*n*(v+1)*(w+1))
  rw [one_mul,← mul_div_assoc,div_lt_div_iff₀ (by positivity) (by positivity),one_mul,← mul_assoc]
  exact_mod_cast h

lemma next_floor (u v : ℕ) :
    Goal.value u v + 1/((v+1:ℕ):ℝ) ≤ (Goal.part u v:ℝ)+1 := by
  rw [Goal.split,add_assoc,← add_div,add_le_add_iff_left,div_le_one (by positivity)]
  exact_mod_cast Goal.small u v

lemma count_margins (n u v w : ℕ) {ε : ℝ} (he : 1/((w+1:ℕ):ℝ) ≤ ε) :
    let c := 3*((1:ℝ)*n/2^(count n v w))
    c ≤ ε ∧ Goal.value u v + c < (Goal.part u v:ℝ)+1 := by
  have h := count_bound n v w
  have h₁ : (1:ℝ) ≤ ((v+1:ℕ):ℝ) := by simp
  have h₂ : (1:ℝ) ≤ ((w+1:ℕ):ℝ) := by simp
  constructor
  · exact h.le.trans ((one_div_le_one_div_of_le (by positivity)
        (le_mul_of_one_le_left (by positivity) h₁)).trans he)
  apply lt_of_lt_of_le _ (next_floor u v)
  exact add_lt_add_right (h.trans_le (one_div_le_one_div_of_le (by positivity)
    (le_mul_of_one_le_right (by positivity) h₂))) _

theorem targets (G : Graph) (u v w : ℕ) {ε : ℝ}
    (h : 2*(v+1) < u) (hc : u.Coprime (v+1)) (he : 1/((w+1:ℕ):ℝ) ≤ ε) :
    let j := count (Fintype.card G.D) v w
    let H := G.board.directedAt 6 1 j u v hc
    let S := G.board.undirected 6 1 j u v hc
    let q := Goal.value u v
    let n := Goal.part u v
    G.Pull H 6 q ε n ∧ G.Pull S 6 q ε n ∧ Sym S := by
  let j := count (Fintype.card G.D) v w
  obtain ⟨hl,sl,ho,so,sy,hd,sd,hh,sh⟩ := G.compare_pair 6 1 j (by decide) h hc
  norm_num at hd sd hh sh
  obtain ⟨top,gap⟩ := count_margins (Fintype.card G.D) u v w he
  have up := G.pair_upper 6 1 j (by decide) h hc (le_refl _)
  have weak := G.pair_upper 6 1 j (by decide) h hc (by simpa using top :
    3*((((1:ℕ):ℝ))*Fintype.card G.D/2^j) ≤ ε)
  obtain ⟨a,b⟩ := up ℚ
  have hmax := maximum_of_bound ho a (by simpa using gap)
  have smax := maximum_of_bound so b (by simpa using gap)
  exact ⟨fun _ => filter_pull hl hmax (fun K _ => (weak K).1) hd hh.mp,
    fun _ => filter_pull sl smax (fun K _ => (weak K).2) sd sh,sy⟩

end RateCut.Graph
