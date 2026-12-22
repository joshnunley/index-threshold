import LP.Boundary
import Programs.Subcubic

/-! The test at three for undirected graphs of maximum missing degree at most three. Brooks'
    theorem and the strict fractional bound are proved here, so no coloring theorem is assumed. -/

namespace RateCut.Cert.Degree
open Frames3
open scoped Classical

theorem near_card {V : Type} [Fintype V] (X : SimpleGraph V) (v : V) :
    (Subcubic.near X Finset.univ v).card = X.degree v := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1
  ext w
  simp [Subcubic.mem_near]

/-- Brooks' theorem for maximum degree three. -/
theorem brooks {V : Type} [Fintype V] (X : SimpleGraph V) (small : ∀ v, X.degree v ≤ 3)
    (free : X.CliqueFree 4) : X.Colorable 3 := by
  obtain ⟨c,hc⟩ := Subcubic.three_colors (X:=X) (S:=Finset.univ)
    (fun v _ => (near_card X v).trans_le (small v)) fun Q _ => free Q
  exact ⟨SimpleGraph.Coloring.mk c fun {u v} e => hc u (Finset.mem_univ u) v (Finset.mem_univ v) e⟩

/-- A subcubic graph without triangles has fractional chromatic number strictly below three. -/
theorem fractional {V : Type} [Fintype V] (X : SimpleGraph V) (small : ∀ v, X.degree v ≤ 3)
    (free : X.CliqueFree 3) : ∃ n w : ℕ, 0 < w ∧ n < 3*w ∧ ∃ s : V → Finset (Fin n),
      (∀ v, w ≤ (s v).card) ∧ ∀ u v, X.Adj u v → Disjoint (s u) (s v) := by
  obtain ⟨I,_,w,hw,hI,s,big,apart⟩ := Subcubic.below_three (X:=X) _ Finset.univ rfl
    (fun v _ => (near_card X v).trans_le (small v)) (by
      intro a _ b _ c _ ab bc ac
      refine free {a,b,c} (SimpleGraph.is3Clique_triple_iff.mpr ⟨ab,ac,bc⟩))
  let e := Fintype.equivFin I
  refine ⟨Fintype.card I,w,hw,hI,fun v => (s v).map e.toEmbedding,fun v => ?_,fun u v h => ?_⟩
  · rw [Finset.card_map]
    exact big v (Finset.mem_univ v)
  exact (Finset.disjoint_map _).mpr (apart u (Finset.mem_univ u) v (Finset.mem_univ v) h)

/-- The missing graph of a symmetric instance. -/
def missing (G : Graph) (h : Sym G) : SimpleGraph G.D where
  Adj i j := j ∈ G.miss i
  symm := ⟨fun i j hj => h j i hj⟩
  loopless := ⟨G.loop⟩

/-- The two weak comparisons at three, for every objective between the unrestricted rate and the
    rates over all fields. -/
theorem test (G : Graph) (h : Sym G) (small : ∀ i, (G.miss i).ncard ≤ 3)
    {P : ℝ → Prop} (lower : ∀ t, P t → G.atMost t)
    (upper : ∀ t, (∀ (K : Type) [Field K], LinearAt G K t) → P t) : G.Test3 P := by
  have degree (i : G.D) : (missing G h).degree i ≤ 3 := by
    apply le_trans (le_of_eq _) (small i)
    rw [← SimpleGraph.card_neighborSet_eq_degree,← Nat.card_eq_fintype_card]
    rfl
  have free {k : ℕ} (hk : ¬ G.Clique k) : (missing G h).CliqueFree k := by
    intro S hS
    obtain ⟨hc,hn⟩ := (SimpleGraph.isNClique_iff _).mp hS
    refine hk ⟨S,by rw [Set.ncard_coe_finset,hn],?_⟩
    exact fun i hi j hj hne => hc hi hj hne.symm
  have low {n} (hn : G.Clique n) {t} (ht : P t) : (n:ℝ) ≤ t := hn.low.broadcast (lower t ht)
  have weak : P 3 ↔ ¬ G.Clique 4 := by
    refine ⟨fun p h4 => ?_,fun hk => upper _ ?_⟩
    · have := low h4 p
      norm_num at this
    obtain ⟨c⟩ := brooks (missing G h) degree (free hk)
    exact Graph.ThreePaint.all ⟨c,fun i j hj => c.valid hj⟩
  refine ⟨weak,⟨?_,?_⟩⟩
  · rintro ⟨p,hl⟩
    refine ⟨weak.mp p,?_⟩
    by_contra h3
    obtain ⟨n,w,hw,hn,s,big,apart⟩ := fractional (missing G h) degree (free h3)
    have hw' : (0:ℝ) < w := by exact_mod_cast hw
    have := hl ((n:ℝ)/w) (upper _ fun K _ =>
      (Graph.Colors.of_sets (G:=G) s big apart).rate hw (by rw [div_mul_cancel₀ _ hw'.ne']) K)
    rw [le_div_iff₀ hw'] at this
    have hn' : (n:ℝ) < 3*w := by exact_mod_cast hn
    linarith
  rintro ⟨h4,h3⟩
  refine ⟨weak.mpr h4,fun t ht => ?_⟩
  simpa using low h3 ht

end RateCut.Cert.Degree
