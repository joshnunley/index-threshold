import Threshold.RateFractionLift

/-! Reducing every rational input threshold to any fixed rational strictly between two and three. -/

namespace RateCut
open Finset Function
open scoped Classical
noncomputable section

namespace Board

open Fraction
variable (G : Board) {a n : ℕ} {r : ℝ}

lemma integer_ne (m b k : ℕ) : Nonempty (G.integer m b k).D := by
  obtain ⟨i⟩ := (G.core m b).pad_ne k (G.core_ne m b)
  exact ⟨(i,Sum.inl ∅)⟩

lemma integer_frame (m b : ℕ) (ha : 0 < a) :
    Framed (single (G.integer m b (a-1)).miss) (a+2) := by
  have h := ((G.core m b).pad (a-1)).unicast_frame (a-1+2)
  rw [show a-1+2+1=a+2 by omega] at h
  exact h

def interior (m b : ℕ) (ha : 0 < a) (hab : a < n+1) (hc : a.Coprime (n+1)) : Graph :=
  Site.fraction (G.integer m b (a-1)) n (penny ha hab hc)

theorem interior_iff (m b : ℕ) (hb : 0 < b)
    (ha : 0 < a) (hab : a < n+1) (hc : a.Coprime (n+1)) :
    (G.interior m b ha hab hc).atMost (rate a (n+1)) ↔ G.atMost ((m:ℝ)/b) := by
  have h := G.integer_iff m b (a-1) hb
  rw [show 3+((a-1:ℕ):ℝ) = a+2 by exact_mod_cast (show 3+(a-1)=a+2 by omega)] at h
  have hn := G.integer_ne m b (a-1)
  exact (Iff.intro (Site.down (by omega) hn) (Site.up (by omega) hn
      (G.integer_frame m b ha))).trans h

theorem interior_low (m b : ℕ) (ha : 0 < a) (hab : a < n+1) (hc : a.Coprime (n+1))
    (p : (G.interior m b ha hab hc).atMost r) : rate a (n+1) ≤ r :=
  Site.low (by omega) (G.integer_ne m b (a-1)) p

end Board

end
end RateCut
