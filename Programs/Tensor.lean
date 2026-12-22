import Programs.Sums

/-! Dimensions of linear codes for two graphs that together miss every pair. Their product is at
    least the number of vertices, over each field. -/

namespace RateCut.Optima
open Finset Function Module Frames3 Block
open scoped Classical
noncomputable section

variable {V K : Type} [Fintype V] [Field K]

lemma Sends.matrices {G : Graph} {a d : ℕ} (h : Sends G K a d) :
    ∃ (R : G.D → Matrix (Fin d) (Fin a) K) (C : G.D → Matrix (Fin a) (Fin d) K),
      (∀ i, R i * C i = 1) ∧ ∀ i, ∀ j ∈ G.miss i, R i * C j = 0 := by
  obtain ⟨F,hF⟩ := h
  choose D hD using fun i => decoder hF (G.loop i) rfl
  refine ⟨fun i => LinearMap.toMatrix' (D i),fun i => LinearMap.toMatrix' (piece i F),?_,?_⟩
  · intro i
    rw [← LinearMap.toMatrix'_comp,(hD i).1,LinearMap.toMatrix'_id]
  intro i j hj
  rw [← LinearMap.toMatrix'_comp,(hD i).2 j hj,map_zero]

/-- The dual pair of lower bounds. -/
theorem product_bound {s t : V → Set V} {hs : ∀ i, i ∉ s i} {ht : ∀ i, i ∉ t i}
    (cover : ∀ i j, i ≠ j → j ∈ s i ∨ j ∈ t i) {a b d e : ℕ}
    (h : Sends ⟨V,s,hs⟩ K a d) (k : Sends ⟨V,t,ht⟩ K b e) :
    Fintype.card V * (d*e) ≤ a*b := by
  obtain ⟨R,C,one,zero⟩ := h.matrices
  obtain ⟨S,D,one',zero'⟩ := k.matrices
  let P : Matrix (V × Fin d × Fin e) (Fin a × Fin b) K :=
    Matrix.of fun x n => R x.1 x.2.1 n.1 * S x.1 x.2.2 n.2
  let Q : Matrix (Fin a × Fin b) (V × Fin d × Fin e) K :=
    Matrix.of fun n x => C x.1 n.1 x.2.1 * D x.1 n.2 x.2.2
  have hPQ : P*Q = 1 := by
    ext ⟨i,x,y⟩ ⟨j,z,w⟩
    have he : (P*Q) (i,x,y) (j,z,w) = (R i * C j) x z * (S i * D j) y w := by
      rw [Matrix.mul_apply,Matrix.mul_apply,Matrix.mul_apply,Fintype.sum_prod_type,
        sum_mul_sum]
      refine sum_congr rfl fun n _ => sum_congr rfl fun m _ => ?_
      simp only [P,Q,Matrix.of_apply]
      ring
    rw [he]
    by_cases hij : i = j
    · subst hij
      rw [one i,one' i,Matrix.one_apply,Matrix.one_apply,Matrix.one_apply]
      by_cases h1 : x = z <;> by_cases h2 : y = w <;> simp [h1,h2]
    rw [Matrix.one_apply_ne (by simp [hij])]
    rcases cover i j hij with h|h
    · rw [zero i j h,Matrix.zero_apply,zero_mul]
    rw [zero' i j h,Matrix.zero_apply,mul_zero]
  have r := Matrix.rank_mul_le_left P Q
  rw [hPQ,Matrix.rank_one] at r
  have r' := r.trans (Matrix.rank_le_card_width P)
  simpa [Fintype.card_prod] using r'

end
end RateCut.Optima
