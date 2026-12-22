import Threshold.RateFieldDown

/-! Rational identities between matrices remain true modulo every sufficiently large prime. -/

namespace RateCut
open Finset Function
open scoped Classical
noncomputable section

namespace Fields
open Frames3 Matrix Module

variable {G : Graph} {I N K L : Type} [Fintype N] [Fintype I] [DecidableEq I]
open Filter

abbrev Pr := {p : ℕ // p.Prime}
local instance isPr (p : Pr) : Fact p.val.Prime := ⟨p.property⟩

def tail : Filter Pr := comap Subtype.val atTop

lemma den (x : ℚ) : ∀ᶠ p in tail, (x.den : ZMod p.val) ≠ 0 := by
  have ht : Tendsto (fun p : Pr => p.val) tail atTop := tendsto_comap
  filter_upwards [ht.eventually (eventually_gt_atTop x.den)] with p hp h
  exact hp.not_ge (Nat.le_of_dvd x.den_pos
    ((CharP.cast_eq_zero_iff (ZMod p.val) p.val x.den).mp h))

lemma sums {Y : Type} (s : Finset Y) (a : Y → ℚ) :
    ∀ᶠ p in tail, ((∑ i ∈ s, a i : ℚ) : ZMod p.val) = ∑ i ∈ s, (a i : ZMod p.val) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    filter_upwards [ih,den (a i),den (∑ j ∈ s, a j)] with p hh hd he
    rw [sum_insert hi,sum_insert hi,Rat.cast_add_of_ne_zero hd he,hh]

def reduce (p : Pr) (A : Matrix N I ℚ) : Matrix N I (ZMod p.val) :=
  A.map (fun q => (q : ZMod p.val))

omit [DecidableEq I] in
lemma multiply (A : Matrix I N ℚ) (B : Matrix N I ℚ) :
    ∀ᶠ p in tail, reduce p (A*B) = reduce p A * reduce p B := by
  have he (i j : I) : ∀ᶠ p in tail, (reduce p (A*B)) i j = (reduce p A * reduce p B) i j := by
    filter_upwards [sums univ (fun k => A i k * B k j),
      eventually_all.mpr (fun k => den (A i k)),eventually_all.mpr (fun k => den (B k j))]
      with p hs ha hb
    simp only [reduce,Matrix.map_apply,Matrix.mul_apply]
    rw [hs]
    exact sum_congr rfl (fun k _ => Rat.cast_mul_of_ne_zero (ha k) (hb k))
  filter_upwards [eventually_all.mpr (fun i => eventually_all.mpr (he i))] with p hp
  exact Matrix.ext (hp · ·)

lemma normal_tail (E : Normal G N I ℚ) :
    ∀ᶠ p in tail, Nonempty (Fitting G N I (ZMod p.val)) := by
  filter_upwards [eventually_all.mpr (fun i => eventually_all.mpr (fun j =>
    multiply (E.row i) (E.col j)))] with p hp
  refine ⟨fun i => reduce p (E.col i),fun i => reduce p (E.row i),?_,?_⟩
  · intro i
    have he : reduce p (1 : Matrix I I ℚ) = 1 :=
      Matrix.map_one _ (Rat.cast_zero) (Rat.cast_one)
    rw [← hp,E.self,he]
    simp
  intro i j h
  rw [← hp,E.zero _ _ h]
  exact Matrix.map_zero _ Rat.cast_zero

theorem rational_tail (E : Fitting G N I ℚ) :
    ∃ b : ℕ, ∀ p ≥ b, ∀ [Fact (Nat.Prime p)], Nonempty (Fitting G N I (ZMod p)) := by
  obtain ⟨b,hb⟩ := eventually_atTop.mp (eventually_comap.mp (normal_tail (Normal.ofFit E)))
  exact ⟨b,fun p h hp => hb p h ⟨p,hp.out⟩ rfl⟩

end Fields

end
end RateCut
