import Edge.Colors

/-! The degree-three decision rules from their two coloring inputs.
    `Programs.Degree` proves the coloring theorems. -/
namespace RateCut.Graph
open Frames3
open scoped Classical
noncomputable section

variable {G : Graph} {w n : ℕ} {r : ℝ}

def Clique (G : Graph) (k : ℕ) :=
  ∃ S : Set G.D, S.ncard = k ∧ ∀ i ∈ S, ∀ j ∈ S, j ≠ i → j ∈ G.miss i

theorem Clique.low (p : G.Clique n) : G.PMlow n := by
  apply HasOrder.pm
  obtain ⟨S,hs,h⟩ := p
  refine ⟨S,?_,hs⟩
  clear hs
  induction S,Set.toFinite S using Set.Finite.induction_on with
  | empty => exact .empty
  | @insert x T hx _ ih =>
    refine .add _ (fun y hy => h x (.inl rfl) y (.inr hy) (by grind)) ?_
    exact ih fun a ha b hb => h a (.inr ha) b (.inr hb)

def ThreePaint (G : Graph) :=
  ∃ c : G.D → Fin 3, ∀ i j, j ∈ G.miss i → c i ≠ c j

def SparsePaint (G : Graph) :=
  ∃ n w : ℕ, 0 < w ∧ 5*n ≤ 14*w ∧
    ∃ s : G.D → Finset (Fin n), (∀ i, w ≤ (s i).card) ∧
      ∀ i j, j ∈ G.miss i → Disjoint (s i) (s j)

theorem ThreePaint.all (p : G.ThreePaint) (K : Type) [Field K] : LinearAt G K 3 := by
  obtain ⟨c,h⟩ := p
  exact (Colors.of_simple (G:=G) c h).rate (by decide) (by norm_num) K

theorem SparsePaint.all (p : G.SparsePaint) (K : Type) [Field K] : LinearAt G K (14/5) := by
  obtain ⟨n,w,hw,hn,s,hi,h⟩ := p
  have hp := Colors.of_sets (G:=G) s hi h
  apply hp.rate hw
  have hn' : 5*(n:ℝ) ≤ 14*w := by exact_mod_cast hn
  linarith

/-- The two weak upper tests are enough to decide equality at three. -/
def Test3 (G : Graph) (P : ℝ → Prop) :=
  (P 3 ↔ ¬ G.Clique 4) ∧
    ((P 3 ∧ ∀ t, P t → 3 ≤ t) ↔ ¬ G.Clique 4 ∧ G.Clique 3)

theorem test_of_colors (brooks : ¬ G.Clique 4 → G.ThreePaint)
    (fractional : ¬ G.Clique 3 → G.SparsePaint)
    {P : ℝ → Prop} (lower : ∀ t, P t → G.atMost t)
    (upper : ∀ t, (∀ (K : Type) [Field K], LinearAt G K t) → P t) : G.Test3 P := by
  have low {n} (hn : G.Clique n) {t} (ht : P t) : (n:ℝ) ≤ t :=
    hn.low.broadcast (lower t ht)
  have weak : P 3 ↔ ¬ G.Clique 4 := by
    refine ⟨fun h h4 => ?_,fun h => upper _ (brooks h).all⟩
    have := low h4 h
    norm_num at this
  refine ⟨weak,⟨?_,?_⟩⟩
  · rintro ⟨h,hl⟩
    refine ⟨weak.mp h,?_⟩
    by_contra h3
    have := hl _ (upper _ (fractional h3).all)
    norm_num at this
  rintro ⟨h4,h3⟩
  refine ⟨weak.mpr h4,fun t ht => ?_⟩
  simpa using low h3 ht

theorem test_three (brooks : ¬ G.Clique 4 → G.ThreePaint)
    (fractional : ¬ G.Clique 3 → G.SparsePaint) :
    G.Test3 G.atMost ∧ G.Test3 (Fields.AnyAt G) ∧
      ∀ (K : Type) [Field K], G.Test3 (fun t => LinearAt G K t) := by
  refine ⟨test_of_colors brooks fractional (fun _ h => h) (fun _ h => Fields.lower (h ℚ)),
    test_of_colors brooks fractional (fun _ => Fields.any_broadcast)
      (fun _ h ε he => ⟨ℚ,inferInstance,h ℚ ε he⟩),?_⟩
  intro K _
  exact test_of_colors brooks fractional (fun _ => Fields.lower) (fun _ h => h K)

end
end RateCut.Graph
