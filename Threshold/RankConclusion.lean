import Threshold.RankField
import Threshold.RankSym
import Threshold.BlockTransfer

/-! Linear classification on the actual directed and symmetric graphs.
    The unrestricted implication on the symmetric graph is one-way. -/
namespace RateCut
open Block Frames3
open scoped Classical
noncomputable section

variable {u v : ℕ}

theorem Board.family_symmetric {Ω : Type 1} {κ : Ω → Type} [∀ a, Field (κ a)]
    (A : Board) (m b j : ℕ) (hb : 0 < b)
    (h : 2*(v+1) < u) (hc : u.Coprime (v+1)) :
    Family κ (A.undirected m b j u v hc).board.game (Goal.value u v) ↔
      Family κ A.game ((m:ℝ)/b) := by
  refine ⟨A.extract_symmetric m b j hb h hc,?_⟩
  intro p ε he
  obtain ⟨a,ha⟩ := p (ε/3/b) (by positivity)
  have hp := A.undirected_up m b j h hc (by positivity)
    (Block.from_encoder (Board.linear_prepared j hb (by positivity) ha))
  have hl : 3*((b:ℝ)*(ε/3/b)/2^j) ≤ ε := by
    rw [mul_div_cancel₀ _ (by positivity : (b:ℝ) ≠ 0)]
    have ht := div_le_self (by positivity : 0 ≤ ε/3)
      (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=j))
    linarith
  exact ⟨a,Block.to_encoder (hp.raise (add_le_add_right hl _))⟩

/-- All comparisons are between the source and the displayed output,
    with no hypothesis on the intermediate game. -/
def Graph.linear_comparison (G H : Graph) (r q : ℝ) : Prop :=
  (∀ (L : Type) [Field L], LinearAt H L q ↔ LinearAt G L r) ∧
  (Fields.AnyAt H q ↔ Fields.AnyAt G r) ∧
  (Fields.PrimeAt H q ↔ Fields.PrimeAt G r)

theorem Graph.compare_fields {G H : Graph} {r q : ℝ}
    (test : ∀ {Ω : Type 1} (κ : Ω → Type) [∀ a, Field (κ a)],
      Family κ H.board.game q ↔ Family κ G.board.game r) :
    G.linear_comparison H r q := by
  have ha : Fields.AnyAt H q ↔ Fields.AnyAt G r := by
    rw [← fields_iff,← fields_iff]
    exact test _
  refine ⟨?_,ha,?_⟩
  · intro L _
    rw [← fixed_iff,← fixed_iff]
    exact test _
  rwa [← Fields.any_iff_prime,← Fields.any_iff_prime]

theorem Graph.exact_linear (G : Graph) (m b j : ℕ) (hb : 0 < b)
    (h : 2*(v+1) < u) (hc : u.Coprime (v+1)) :
    let D := G.board.universal m b u v hc
    let S := G.board.undirected m b j u v hc
    let r := (m:ℝ)/b
    let q := Goal.value u v
    G.linear_comparison D r q ∧ G.linear_comparison S r q ∧ Sym S ∧
    (∀ t, D.atMost t → q ≤ t) ∧ (∀ t, S.atMost t → q ≤ t) ∧
    (D.atMost q ↔ G.atMost r) ∧ (S.atMost q → G.atMost r) := by
  obtain ⟨symm,lo,down⟩ := G.board.undirected_spec m b j hb h hc
  refine ⟨compare_fields ?_,compare_fields ?_,symm,
    fun _ => G.board.universal_low m b h hc,lo,G.board.universal_iff m b hb h hc,down⟩
  · intro Ω κ _
    exact G.board.family_universal m b hb h hc
  intro Ω κ _
  exact G.board.family_symmetric m b j hb h hc

end
end RateCut
