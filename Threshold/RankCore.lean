import Threshold.RankCopy
import Threshold.RateThree

/-! Converse through the actual directed preparation, including the
    intermediate groupcast games and rational input threshold. -/
namespace RateCut.Board
open Block
open scoped Classical
noncomputable section

variable {Ω : Type 1} {κ : Ω → Type} [∀ a, Field (κ a)]
    {n : ℕ} {G : Board} {r : ℝ}

theorem extract_unicast (G : Board) (n : ℕ)
    (p : Family κ (G.unicast n).board.game (n+1:ℝ)) :
    Family κ G.game (n+1:ℝ) :=
  Block.unit (T:=∅) (ι:=Clones.anchor (k:=n)) (by positivity) G.ok
    (fun b hb => Clones.payload (G:=G.game) b hb) p

theorem extract_double (G : Board) (n : ℕ)
    (p : Family κ (G.doubleAt n).game (n+3:ℝ)) :
    Family κ G.game (2*((n:ℝ)+2)) := by
  let H := (G.unicast (2*n+3)).board
  have hp : Family κ H.game (Half.before n) := by
    refine Block.extract (P:=Half.Want H.game n) (T:={none}) (ι:=Half.old (n:=n))
      (by unfold Half.before; positivity) (e:=1/2) (by norm_num) ?_ p
    intro b hb
    refine ⟨Half.payload hb,?_⟩
    intro i
    rw [show insert (Half.old (n:=n) i) {none} =
      ({none,Half.old i} : Set (Half.Wire H.D n)) by ext; simp [or_comm],
      (Half.main_rank hb i).1,hb.one (Half.proper H.game n) none]
    norm_num
  have eq : ((2*n+3:ℕ):ℝ)+1 = Half.before n := by unfold Half.before; push_cast; ring
  rw [← eq] at hp
  have h := G.extract_unicast _ hp
  rw [eq] at h
  exact h

theorem extract_isolate (G : Board) (hr : 0 ≤ r)
    (p : Family κ G.isolate.game (r+1)) : Family κ G.game r := by
  refine Block.unit (P:=G.More) (T:={none}) (ι:=some) hr G.ok ?_ p
  intro b hb
  constructor
  · rw [hb.one G.isolate.ok,one_mul,add_comm 1 r]
    exact b.cap _
  intro i J hi hg
  rw [Set.singleton_union]
  exact (hb _ _ (by simp [hi]) (More.old i J hi hg)).ge

theorem extract_pad (G : Board) (n : ℕ) (hr : 0 ≤ r)
    (p : Family κ (G.pad n).game (r+n)) : Family κ G.game r := by
  induction n with
  | zero => simpa [pad] using p
  | succ n ih =>
    rw [show G.pad (n+1) = (G.pad n).isolate from Function.iterate_succ_apply' ..,
      Nat.cast_succ,← add_assoc] at p
    exact ih ((G.pad n).extract_isolate (by positivity) p)

theorem extract_reduce (G : Board) (n : ℕ)
    (p : Family κ (G.reduce n).game 3) : Family κ G.game (n+3:ℝ) := by
  induction n using Nat.strong_induction_on generalizing G with
  | h n ih =>
    rw [reduce] at p
    by_cases hn : n = 0
    · rw [dite_eq_left hn] at p; subst n; simpa using p
    rw [dite_eq_right hn] at p
    have hp := (G.pad (1-n%2)).extract_double (n/2) (ih _ (by omega) _ p)
    rw [show 2 * (((n/2:ℕ):ℝ)+2) = (n+3:ℝ)+((1-n%2:ℕ):ℝ) by
      exact_mod_cast (show 2*(n/2+2) = n+3+(1-n%2) by omega)] at hp
    exact G.extract_pad _ (by positivity) hp

theorem extract_core (G : Board) (m b : ℕ) (hb : 0 < b)
    (p : Family κ (G.core m b).game 3) :
    Family κ G.game ((m:ℝ)/b) := by
  have hp := ((G.repeatGame b).pad 3).extract_reduce m p
  have h : Family κ (G.repeatGame b).game (m:ℝ) :=
    (G.repeatGame b).extract_pad 3 (by positivity) (by simpa)
  refine extract_copies hb (by positivity) ?_
  rwa [mul_div_cancel₀ _ (by positivity : (b:ℝ) ≠ 0)]

end
end RateCut.Board
