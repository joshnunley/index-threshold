import Threshold.RankTarget

/-! A single pair of outputs. The graph H here starts after j extra
    contractions, in contrast to the earlier operational instance universal. -/
namespace RateCut
open Block Frames3
open scoped Classical
noncomputable section

variable {u v : ℕ}

namespace Board
variable (A : Board)

def directedAt (m b j u v : ℕ) (hc : u.Coprime (v+1)) :=
  (A.directedThree m b j).directAbove u v hc

theorem direct_order (m b j : ℕ) : (A.directedThree m b j).FullOrder 3 :=
  ((A.core m b).compress j).unicast_order

theorem family_direct {Ω : Type 1} {κ : Ω → Type} [∀ a, Field (κ a)]
    (m b j : ℕ) (hb : 0 < b) (h : 2*(v+1) < u) (hc : u.Coprime (v+1)) :
    Family κ (A.directedAt m b j u v hc).board.game (Goal.value u v) ↔
      Family κ A.game ((m:ℝ)/b) := by
  constructor
  · intro p
    have hd := Graph.direct_down (A.directedThree_ne m b j) h hc p
    refine A.extract_core _ _ hb ((A.core m b).extract_compress j ?_)
    have hp := ((A.core m b).compress j).extract_unicast (κ:=κ) 2
      (by norm_num; exact hd)
    norm_num at hp
    exact hp
  intro p ε he
  obtain ⟨a,ha⟩ := p (ε/b) (by positivity)
  have hp := Board.linear_prepared j hb (by positivity) ha
  rw [mul_div_cancel₀ _ (by positivity : (b:ℝ) ≠ 0)] at hp
  exact ⟨a,Graph.direct_upper (A.directedThree_ne m b j) (A.direct_order m b j)
    h hc he.le (hp.raise (add_le_add_right (div_le_self he.le (one_le_pow₀ (by norm_num))) _))⟩

end Board

namespace Graph

def PairResult (G H S : Graph) (r q : ℝ) (l : ℕ) : Prop :=
  H.PMlow q ∧ S.PMlow q ∧ H.HasOrder l ∧ S.HasOrder l ∧ Sym S ∧
  G.linear_comparison H r q ∧ G.linear_comparison S r q ∧
  (H.atMost q ↔ G.atMost r) ∧ (S.atMost q → G.atMost r)

theorem compare_pair (G : Graph) (m b j : ℕ) (hb : 0 < b)
    (h : 2*(v+1) < u) (hc : u.Coprime (v+1)) :
    G.PairResult (G.board.directedAt m b j u v hc) (G.board.undirected m b j u v hc)
      ((m:ℝ)/b) (Goal.value u v) (Goal.part u v) := by
  let A := G.board
  have hn := A.directedThree_ne m b j
  have ft := A.direct_order m b j
  have sn := A.symmetricThree_ne m b j
  have st := (Ports.covered (Mirror.symmetric (A.directedThree m b j))).ordered
  obtain ⟨hl,ho,_,_⟩ := promises hn (ft.some hn) h hc
  obtain ⟨_,_,sl,so⟩ := promises sn (st.some sn) h hc
  obtain ⟨_,symLin,sym,_,_,_,down⟩ := G.exact_linear m b j hb h hc
  exact ⟨hl,sl,ho,so,sym,compare_fields (fun _ => A.family_direct m b j hb h hc),symLin,
    (direct_iff hn ft h hc).trans (A.directedThree_iff m b j hb),down⟩

end Graph
end
end RateCut
