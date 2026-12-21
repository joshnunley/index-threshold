import Threshold.RatePartsQ

/-! Universal comparison at any fixed rational rate above two, for arbitrary nonlinear encoders. -/

namespace RateCut
open Finset Function
open scoped Classical
noncomputable section

namespace Board
open Goal
variable (G : Board) {u v : ℕ} {r : ℝ}

/-- A single explicit directed single-unicast graph for every instance,
input bound m/b and reduced target u/(v+1) strictly above two.
All branches depend only on finite combinatorial or arithmetic data. -/
def universal (m b : ℕ) (u v : ℕ) (hc : u.Coprime (v+1)) : Graph :=
  if h : rem u v = 0 then
    G.integer m b (Goal.part u v-3)
  else
    (G.interior m b (Nat.pos_of_ne_zero h) (small u v) (reduced hc)).shift (Goal.part u v-2)

theorem universal_iff (m b : ℕ) (hb : 0 < b)
    (h : 2*(v+1) < u) (hc : u.Coprime (v+1)) :
    (G.universal m b u v hc).atMost (value u v) ↔ G.atMost ((m:ℝ)/b) := by
  unfold universal
  split
  · rename_i hz
    rw [Goal.integer h hz]
    exact G.integer_iff _ _ _ hb
  rw [Graph.shift_iff,Goal.interior h,add_sub_cancel_right]
  exact G.interior_iff _ _ hb _ _ _

theorem universal_low (m b : ℕ) (h : 2*(v+1) < u) (hc : u.Coprime (v+1))
    (p : (G.universal m b u v hc).atMost r) : value u v ≤ r := by
  unfold universal at p
  split at p
  · rename_i hz
    rw [Goal.integer h hz]
    exact G.integer_low _ _ _ p
  rw [Graph.shift_iff] at p
  rw [Goal.interior h]
  exact le_sub_iff_add_le.mp (G.interior_low _ _ _ _ _ p)

end Board

end
end RateCut
