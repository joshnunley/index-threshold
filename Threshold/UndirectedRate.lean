import Threshold.Undirected

/-! The output is a simple undirected graph at every reduced target.
    Both the lower bound and the converse start with arbitrary finite encoders. -/
namespace RateCut
open Function Fraction
open scoped Classical
noncomputable section

namespace Graph
variable (G : Graph) {u v : ℕ} {r : ℝ}

/-- Change three to the reduced target without assuming directed local receivers on the output. -/
def aboveTwo (u v : ℕ) (hc : u.Coprime (v+1)) : Graph :=
  if h : Goal.rem u v = 0 then
    G.shift (Goal.part u v-3)
  else
    (Site.fraction (G.shift (Goal.rem u v-1)) v
      (penny (Nat.pos_of_ne_zero h) (Goal.small u v) (Goal.reduced hc))).reciprocal.shift
      (Goal.part u v-2)

lemma aboveTwo_sym (s : Sym G) (hc : u.Coprime (v+1)) : Sym (G.aboveTwo u v hc) := by
  unfold aboveTwo
  split
  · exact G.shift_sym s _
  exact shift_sym _ (reciprocal_sym _) _

theorem aboveTwo_down (hn : Nonempty G.D) (h : 2*(v+1) < u) (hc : u.Coprime (v+1))
    (p : (G.aboveTwo u v hc).atMost (Goal.value u v)) : G.atMost 3 := by
  unfold aboveTwo at p
  split at p
  · rename_i hz
    rwa [shift_iff,Goal.integer h hz,add_sub_cancel_right] at p
  rename_i hz
  rw [shift_iff,Goal.interior h,add_sub_cancel_right] at p
  have hi := Goal.small u v
  have ht := Site.down (show 0 < v by omega) (G.shift_ne hn _) (reciprocal_down _ p)
  rw [shift_iff] at ht
  have eq : (Goal.rem u v:ℝ)+2-((Goal.rem u v-1:ℕ):ℝ) = 3 := by
    rw [Nat.cast_sub (by omega : 1 ≤ Goal.rem u v)]
    push_cast
    ring
  rwa [eq] at ht

theorem aboveTwo_low (hn : Nonempty G.D) (lo : ∀ s : ℝ, G.atMost s → 3 ≤ s)
    (h : 2*(v+1) < u) (hc : u.Coprime (v+1))
    (p : (G.aboveTwo u v hc).atMost r) : Goal.value u v ≤ r := by
  unfold aboveTwo at p
  split at p
  · rename_i hz
    rw [shift_iff] at p
    rw [Goal.integer h hz]
    exact le_sub_iff_add_le.mp (lo _ p)
  rw [shift_iff] at p
  rw [Goal.interior h]
  have hi := Goal.small u v
  exact le_sub_iff_add_le.mp
    (Site.low (show 0 < v by omega) (G.shift_ne hn _) (reciprocal_down _ p))

end Graph

namespace Board
variable (G : Board) {u v : ℕ}

/-- First reduce to three with j extra contraction rounds. Then use the paired
    graph, split incidences, shift, and where necessary use reciprocal paths. -/
def undirected (m b j u v : ℕ) (hc : u.Coprime (v+1)) :=
  (G.symmetricThree m b j).aboveTwo u v hc

theorem undirected_spec (m b j : ℕ) (hb : 0 < b) (h : 2*(v+1) < u) (hc : u.Coprime (v+1)) :
    Sym (G.undirected m b j u v hc) ∧
    (∀ r, (G.undirected m b j u v hc).atMost r → Goal.value u v ≤ r) ∧
    ((G.undirected m b j u v hc).atMost (Goal.value u v) → G.atMost ((m:ℝ)/b)) := by
  obtain ⟨s,_,_,lo,d⟩ := G.symmetricThree_spec m b j hb
  have hn := G.symmetricThree_ne m b j
  exact ⟨Graph.aboveTwo_sym _ s hc,fun _ => Graph.aboveTwo_low _ hn lo h hc,
    fun p => d (Graph.aboveTwo_down _ hn h hc p)⟩

end Board
end
end RateCut
