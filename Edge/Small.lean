import Threshold.RankUniform
import Threshold.Small

/-! Boundary at two, uniformly over coefficient fields. -/
namespace RateCut.Graph
open Block Frames3 Module Threshold
open scoped Classical
noncomputable section

variable {G : Graph} {r : ℝ} {K : Type} [Field K]

theorem paint_linear (K : Type) [Field K] [Infinite K]
    (p : Aligned G.board.game) : LinearAt G K 2 := by
  obtain ⟨c,hc⟩ := p
  let u : Set G.board.D → K := fun s => Infinite.natEmbedding K (Fintype.equivFin _ s).val
  have inj : Function.Injective u := fun _ _ e =>
    (Fintype.equivFin _).injective (Fin.ext ((Infinite.natEmbedding K).injective e))
  have h : Paint G.board.game (u ∘ c) := by
    intro i J hi hj
    exact ⟨fun j hj' k hk => congrArg u ((hc i J hi hj).1 j hj' k hk),
      fun j hj' eq => (hc i J hi hj).2 j hj' (inj eq)⟩
  let F : (G.board.D → K) →ₗ[K] K × K := {
    toFun := fun x => (∑ i, x i, ∑ i, (u ∘ c) i * x i)
    map_add' := by
      intro x y
      simp [mul_add,Finset.sum_add_distrib]
    map_smul' := by
      intro a x
      simp [mul_left_comm,Finset.mul_sum] }
  apply from_encoder
  intro ε he
  refine ⟨K,K × K,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,F,by simp,paint_valid h,?_⟩
  rw [finrank_prod]
  simp
  linarith

theorem linear_at_two_iff (K : Type) [Field K] :
    LinearAt G K 2 ↔ Aligned G.board.game := by
  constructor
  · exact fun p => (aligned_iff G.board.ok).mp (Fields.lower p)
  intro p
  exact (Fields.same (L:=AlgebraicClosure K)).mp (paint_linear _ p)

theorem linear_below_iff (K : Type) [Field K] (hr : r < 2) :
    LinearAt G K r ↔ 0 ≤ r ∧ (Nonempty G.D → 1 ≤ r) ∧ Clear G.board.game := by
  constructor
  · exact fun p => (below_iff G.board.ok hr).mp (Fields.lower p)
  rintro ⟨h,h',clear⟩
  apply from_encoder
  by_cases ne : Nonempty G.D
  · let F : (G.D → K) →ₗ[K] K := {
      toFun := fun x => ∑ i, x i
      map_add' := by intro x y; simp [Finset.sum_add_distrib]
      map_smul' := by intro a x; simp [Finset.mul_sum] }
    intro ε he
    refine ⟨K,K,inferInstance,inferInstance,inferInstance,inferInstance,
      inferInstance,inferInstance,F,by simp,?_,by simp; linarith [h' ne]⟩
    intro i J hi hj x y eq known
    have z := clear i J hi hj
    rw [z] at known
    rw [look_eq] at known
    have d := Finset.sum_congr (s₂ := Finset.univ.erase i) rfl
      (show ∀ k ∈ Finset.univ.erase i, x k = y k from fun k hk =>
        known k (by simpa using (Finset.mem_erase.mp hk).1))
    change (∑ i, x i) = ∑ i, y i at eq
    rw [← Finset.add_sum_erase _ x (Finset.mem_univ i),
        ← Finset.add_sum_erase _ y (Finset.mem_univ i),d] at eq
    exact add_right_cancel eq
  have empty : Fintype.card G.D = 0 := Fintype.card_eq_zero_iff.mpr (not_nonempty_iff.mp ne)
  exact (Board.linear_send K G.board).raise (by change (Fintype.card G.D:ℝ) ≤ r; simpa [empty])

theorem all_small (G : Graph) (hr : r ≤ 2) :
    (G.atMost r ↔ ∀ (L : Type) [Field L], LinearAt G L r) ∧
    (Fields.AnyAt G r ↔ G.atMost r) ∧
    (∀ (L : Type) [Field L], LinearAt G L r ↔ G.atMost r) := by
  have up (p : G.atMost r) (L : Type) [Field L] : LinearAt G L r := by
    rcases hr.eq_or_lt with he|he
    · subst r
      exact (linear_at_two_iff L).mpr ((aligned_iff G.board.ok).mp p)
    exact (linear_below_iff L he).mpr ((below_iff G.board.ok he).mp p)
  exact ⟨⟨up,fun h => Fields.lower (h ℚ)⟩,
    ⟨Fields.any_broadcast,fun p ε he => ⟨ℚ,inferInstance,up p ℚ ε he⟩⟩,
    fun L _ => ⟨Fields.lower,fun p => up p L⟩⟩

end
end RateCut.Graph
