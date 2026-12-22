import Threshold.RankPair

/-! A common positive contraction count proves the upper tolerance
    simultaneously over all fields and forces both acyclic maxima. -/
namespace RateCut.Graph
open Block Frames3
open scoped Classical
noncomputable section

variable {G : Graph} {m b j u v : ℕ} {q r ε : ℝ}

theorem PMlow.broadcast (lo : G.PMlow q) (p : G.atMost r) : q ≤ r := by
  obtain ⟨L⟩ := p.possible.limit
  exact lo _ L.box L.meets

theorem PMlow.linear (lo : G.PMlow q) {K : Type} [Field K] (p : LinearAt G K r) : q ≤ r := by
  obtain ⟨b,hb,_⟩ := Block.limit _ (Block.fixed_iff.mpr p)
  exact lo _ b hb

theorem PMlow.any (lo : G.PMlow q) (p : Fields.AnyAt G r) : q ≤ r := by
  obtain ⟨b,hb,_⟩ := Block.limit _ (Block.fields_iff.mpr p)
  exact lo _ b hb

theorem pair_upper (G : Graph) (m b j : ℕ) (hb : 0 < b)
    (h : 2*(v+1) < u) (hc : u.Coprime (v+1))
    (hj : 3*((b:ℝ)*Fintype.card G.D/2^j) ≤ ε) :
    ∀ (K : Type) [Field K],
      LinearAt (G.board.directedAt m b j u v hc) K (Goal.value u v + ε) ∧
      LinearAt (G.board.undirected m b j u v hc) K (Goal.value u v + ε) := by
  intro K _
  let d : ℝ := Fintype.card G.D
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have hp : Rate G.board.game K ((m:ℝ)/b+d) :=
    (Board.linear_send K G.board).raise (le_add_of_nonneg_left (by positivity))
  have he : (b:ℝ)*d/2^j ≤ ε := by
    change 3*((b:ℝ)*d/2^j) ≤ ε at hj
    linarith [show 0 ≤ (b:ℝ)*d/2^j by positivity]
  have h₁ := Graph.direct_upper (G.board.directedThree_ne m b j) (G.board.direct_order m b j)
    h hc (by positivity) (Board.linear_prepared j hb hd hp)
  have h₂ := (G.transfer m b j hb h hc).2.1 hd (from_encoder hp)
  exact ⟨from_encoder (h₁.raise (add_le_add_right he _)),h₂.raise (add_le_add_right hj _)⟩

lemma floor_gap (u v : ℕ) : Goal.value u v < (Goal.part u v:ℝ)+1 := by
  rw [Goal.split]
  exact add_lt_add_right (div_lt_one (by positivity : 0 < ((v+1:ℕ):ℝ)) |>.mpr
    (by exact_mod_cast Goal.small u v)) _

lemma maximum_of_bound {n : ℕ} (hn : G.HasOrder n)
    (p : LinearAt G ℚ r) (hr : r < n+1) : G.Maximum n := by
  refine ⟨hn,?_⟩
  intro S hs
  have ht : (S.ncard:ℝ) < n+1 := lt_of_le_of_lt (hs.cap p) hr
  have hu : S.ncard < n+1 := by exact_mod_cast ht
  exact Nat.le_of_lt_succ hu

/-- The simultaneous promised instance in the change-of-threshold theorem.
    The acyclic number is given by the integer quotient u/(v+1). -/
theorem threshold_pair (G : Graph) (m b : ℕ) (hb : 0 < b)
    (h : 2*(v+1) < u) (hc : u.Coprime (v+1)) (he : 0 < ε) :
    ∃ j : ℕ, 0 < j ∧
      let H := G.board.directedAt m b j u v hc
      let S := G.board.undirected m b j u v hc
      let q := Goal.value u v
      let l := Goal.part u v
      G.PairResult H S ((m:ℝ)/b) q l ∧ H.Maximum l ∧ S.Maximum l ∧
      (∀ (K : Type) [Field K], LinearAt H K (q+ε) ∧ LinearAt S K (q+ε)) := by
  let q := Goal.value u v
  let l := Goal.part u v
  let t := min ε (((l:ℝ)+1-q)/2)
  have hq : q < l+1 := floor_gap u v
  have ht : 0 < t := lt_min he (half_pos (sub_pos.mpr hq))
  have ht' : t ≤ ε := min_le_left _ _
  have hl : q+t < l+1 := by linarith [show t ≤ ((l:ℝ)+1-q)/2 from min_le_right _ _]
  let d : ℝ := Fintype.card G.D
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (3*(b*d)/t) (by norm_num : (1:ℝ) < 2)
  have hp : 3*((b:ℝ)*d/2^(j+1)) ≤ t := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity : (0:ℝ) < 2^(j+1)),pow_succ]
    have hy := (div_lt_iff₀ ht).mp hj
    nlinarith [mul_nonneg (show (0:ℝ) ≤ 2^j by positivity) ht.le]
  have hpair := G.compare_pair m b (j+1) hb h hc
  obtain ⟨h₁,h₂⟩ := G.pair_upper m b (j+1) hb h hc hp ℚ
  exact ⟨j+1,Nat.succ_pos j,hpair,maximum_of_bound hpair.2.2.1 h₁ hl,
    maximum_of_bound hpair.2.2.2.1 h₂ hl,G.pair_upper m b (j+1) hb h hc (hp.trans ht')⟩

end
end RateCut.Graph
