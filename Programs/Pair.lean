import Programs.Links
import Edge.Filter

/-! The undirected graph of the change of threshold, for an arbitrary order at each
    split vertex. The last theorem is the undirected half of `Graph.threshold_pair`. -/

namespace RateCut
open Block Frames3
open scoped Classical
noncomputable section

namespace Links
variable {G : Graph} {u v : ℕ} {K : Type} [Field K] {δ : ℝ}

/-- Pair the two directions, then split the incidences in the order `o`. -/
def symmetric (G : Graph) (o : Order (Mirror.graph G)) : Graph :=
  graph o (Mirror.symmetric G)

variable (o : Order (Mirror.graph G))

theorem symmetric_ne (hn : Nonempty G.D) : Nonempty (symmetric G o).D := by
  obtain ⟨i⟩ := hn
  exact ⟨Ports.old (G:=Mirror.graph G) (Mirror.old i)⟩

theorem symmetric_down (p : (symmetric G o).atMost 3) : G.atMost 3 :=
  Mirror.down _ (down o _ p)

theorem symmetric_extract {Ω : Type 1} {κ : Ω → Type} [∀ a, Field (κ a)]
    (p : Family κ (symmetric G o).board.game 3) : Family κ G.board.game 3 :=
  Mirror.extract_graph G (extract o _ p)

theorem symmetric_up (hδ : 0 ≤ δ) (p : LinearAt G K (3+δ)) :
    LinearAt (symmetric G o) K (3+3*δ) := by
  intro ε he
  obtain ⟨N,I,fn,fi,di,hi,hr,⟨E⟩⟩ := p (ε/3) (by positivity)
  obtain ⟨M,J,fm,fj,dj,m,hm,hc,hl,⟨F⟩⟩ := E.convert
  refine ⟨M,J,fm,fj,dj,by rw [hc]; positivity,?_,split o (Mirror.symmetric G) F ?_⟩
  · rw [hl,hc,Nat.cast_mul,Nat.cast_mul,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    by_cases h : 3 * Fintype.card I ≤ Fintype.card N
    · rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub h]
      push_cast
      linarith
    rw [Nat.sub_eq_zero_of_le (le_of_not_ge h),mul_zero,add_zero]
    push_cast
    linarith [mul_nonneg (add_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) hδ) he.le)
      (Nat.cast_nonneg (α:=ℝ) (Fintype.card I))]
  rw [hl,hc,← mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
end Links

namespace Board
variable (A : Board) {u v : ℕ}

/-- The undirected output, with the split order supplied. -/
def linked (m b j u v : ℕ) (hc : u.Coprime (v+1))
    (o : Links.Order (Mirror.graph (A.directedThree m b j))) : Graph :=
  (Links.symmetric (A.directedThree m b j) o).aboveTwo u v hc

variable (m b j : ℕ) (hb : 0 < b) (h : 2*(v+1) < u) (hc : u.Coprime (v+1))
  (o : Links.Order (Mirror.graph (A.directedThree m b j)))

theorem linked_sym : Sym (A.linked m b j u v hc o) :=
  Graph.aboveTwo_sym _ (Links.symm o _) hc

include h in
theorem linked_up {K : Type} [Field K] {δ : ℝ} (hδ : 0 ≤ δ)
    (p : LinearAt (A.directedThree m b j) K (3+δ)) :
    LinearAt (A.linked m b j u v hc o) K (Goal.value u v+3*δ) :=
  Graph.aboveTwo_up (Links.symmetric_ne o (A.directedThree_ne m b j)) (Links.symm o _)
    (Links.covered o _) h hc (by positivity) (Links.symmetric_up o hδ p)

include hb h in
theorem linked_down (p : (A.linked m b j u v hc o).atMost (Goal.value u v)) :
    A.atMost ((m:ℝ)/b) :=
  (A.directedThree_iff m b j hb).mp (Links.symmetric_down o
    (Graph.aboveTwo_down _ (Links.symmetric_ne o (A.directedThree_ne m b j)) h hc p))

include hb h in
theorem family_linked {Ω : Type 1} {κ : Ω → Type} [∀ a, Field (κ a)] :
    Family κ (A.linked m b j u v hc o).board.game (Goal.value u v) ↔
      Family κ A.game ((m:ℝ)/b) := by
  constructor
  · intro p
    have hs := (Links.symmetric _ o).extract_target
      (Links.symmetric_ne o (A.directedThree_ne m b j)) h hc p
    have hd := Links.symmetric_extract o hs
    refine A.extract_core _ _ hb ((A.core m b).extract_compress j ?_)
    have hp := ((A.core m b).compress j).extract_unicast (κ:=κ) 2
      (by norm_num; exact hd)
    norm_num at hp
    exact hp
  intro p ε he
  obtain ⟨a,ha⟩ := p (ε/3/b) (by positivity)
  have hp := A.linked_up m b j h hc o (by positivity)
    (Block.from_encoder (Board.linear_prepared j hb (by positivity) ha))
  have hl : 3*((b:ℝ)*(ε/3/b)/2^j) ≤ ε := by
    rw [mul_div_cancel₀ _ (by positivity : (b:ℝ) ≠ 0)]
    have ht := div_le_self (by positivity : 0 ≤ ε/3)
      (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=j))
    linarith
  exact ⟨a,Block.to_encoder (hp.raise (add_le_add_right hl _))⟩
end Board

namespace Graph
variable {u v : ℕ}

/-- Every clause concerns the one displayed undirected graph. -/
theorem linked_spec (G : Graph) (m b j : ℕ) (hb : 0 < b)
    (h : 2*(v+1) < u) (hc : u.Coprime (v+1))
    (o : Links.Order (Mirror.graph (G.board.directedThree m b j)))
    {ε : ℝ} (hj : 3*((b:ℝ)*Fintype.card G.D/2^j) ≤ ε)
    (gap : Goal.value u v + 3*((b:ℝ)*Fintype.card G.D/2^j) < (Goal.part u v:ℝ)+1) :
    let S := G.board.linked m b j u v hc o
    let q := Goal.value u v
    let r := (m:ℝ)/b
    Sym S ∧ S.PMlow q ∧ S.Maximum (Goal.part u v) ∧ S.AllLinear (q+ε) ∧
      G.linear_comparison S r q ∧ (S.atMost q → G.atMost r) := by
  intro S q r
  have hn := Links.symmetric_ne o (G.board.directedThree_ne m b j)
  have st := (Links.covered o (Mirror.symmetric (G.board.directedThree m b j))).ordered
  obtain ⟨_,_,sl,so⟩ := promises (G:=Links.symmetric _ o) hn (st.some hn) h hc
  have up (K : Type) [Field K] :
      LinearAt S K (q + 3*((b:ℝ)*Fintype.card G.D/2^j)) := by
    have hp : Rate G.board.game K ((m:ℝ)/b+Fintype.card G.D) :=
      (Board.linear_send K G.board).raise (le_add_of_nonneg_left (by positivity))
    exact G.board.linked_up m b j h hc o (by positivity)
      (Graph.prepare_linear j hb (Nat.cast_nonneg _) (from_encoder hp))
  refine ⟨G.board.linked_sym m b j hc o,sl,maximum_of_bound so (up ℚ) gap,
    fun K _ => (up K).raise (add_le_add_right hj _),compare_fields ?_,
    G.board.linked_down m b j hb h hc o⟩
  intro Ω κ _
  exact G.board.family_linked m b j hb h hc o
end Graph
end
end RateCut
