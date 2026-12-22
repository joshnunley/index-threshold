import Threshold.BlockContraction
import Threshold.BlockFactors
import Threshold.Joint

/-! Feed the actual directed linear comparison into the symmetric proof. -/
namespace RateCut
open Frames3
open scoped Classical
noncomputable section

variable {G : Graph} {K : Type} [Field K] {m b u v : ℕ} {δ : ℝ}

theorem Graph.prepare_linear (j : ℕ) (hb : 0 < b) (hδ : 0 ≤ δ)
    (p : LinearAt G K ((m:ℝ)/b+δ)) :
    LinearAt (G.board.directedThree m b j) K (3 + b*δ / 2^j) :=
  Block.from_encoder (Board.linear_prepared j hb hδ (Block.to_encoder p))

theorem Graph.prepare_any (j : ℕ) (hb : 0 < b)
    (p : Fields.AnyAt G ((m:ℝ)/b)) :
    Fields.AnyAt (G.board.directedThree m b j) 3 := by
  intro ε he
  let δ := ε / 2 / b
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨L,f,N,I,fn,fi,di,hi,hr,hf⟩ := p δ hd
  have hp : LinearAt G L ((m:ℝ)/b+δ) := by
    intro η hη
    exact ⟨N,I,fn,fi,di,hi,hr.trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right hη.le) (Nat.cast_nonneg _)),hf⟩
  have ht : (b:ℝ)*δ/2^j ≤ ε/2 := by
    unfold δ
    rw [mul_div_cancel₀ _ (by positivity : (b:ℝ) ≠ 0)]
    exact div_le_self (by positivity) (one_le_pow₀ (by norm_num))
  have hq := (Graph.prepare_linear j hb hd.le hp).raise
    (add_le_add_right ht (3:ℝ)) (ε/2) (by positivity)
  rw [show (3:ℝ)+ε/2+ε/2 = 3+ε by ring] at hq
  exact ⟨L,f,hq⟩

/-- All clauses concern one and the same undirected graph.
    Both linear forward hypotheses are on the original input. -/
theorem Graph.transfer (G : Graph) (m b j : ℕ) (hb : 0 < b)
    (h : 2*(v+1) < u) (hc : u.Coprime (v+1)) :
    let S := G.board.undirected m b j u v hc
    let q := Goal.value u v
    Sym S ∧
    (∀ {L : Type} [Field L] {η : ℝ}, 0 ≤ η →
      LinearAt G L ((m:ℝ)/b+η) → LinearAt S L (q+3*(b*η/2^j))) ∧
    (∀ {L : Type} [Field L], LinearAt G L ((m:ℝ)/b) → LinearAt S L q) ∧
    (Fields.AnyAt G ((m:ℝ)/b) → Fields.AnyAt S q) ∧
    (∀ r, S.atMost r → q ≤ r) ∧
    (S.atMost q → G.atMost ((m:ℝ)/b)) := by
  obtain ⟨s,upper,lin,any,low,down⟩ := G.board.joint m b j hb h hc
  refine ⟨s,?_,?_,fun p => any (Graph.prepare_any j hb p),low,down⟩
  · intro L f η hη p
    exact upper (by positivity) (Graph.prepare_linear j hb hη p)
  intro L f p
  apply lin
  exact Block.from_encoder (Board.prepared_zero j hb (Block.to_encoder p))

end
end RateCut
