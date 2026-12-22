import Threshold.RankFraction
import Threshold.UndirectedRate

/-! Reverse the exact sequence of graphs used for symmetric targets.
    The only rank witnesses used here are the limiting boxes derived
    from actual encoders in Block.extract. -/
namespace RateCut
open Block Frames3 Fraction
open scoped Classical
noncomputable section

variable {Ω : Type 1} {κ : Ω → Type} [∀ a, Field (κ a)]
    {G : Graph} {u v : ℕ}

theorem Mirror.extract_graph (G : Graph)
    (p : Family κ (graph G).board.game 3) : Family κ G.board.game 3 := by
  refine Block.unit (T:=∅) (ι:=old) (by norm_num) G.board.ok ?_ p
  intro b hb
  constructor
  · simp only [b.zero,zero_add,one_mul]
    exact b.cap _
  rintro i J _ (rfl : J = G.miss i)
  simp only [Set.empty_union]
  exact (lower (Bound3.of_graph (G:=graph G) hb) i).ge

theorem Ports.extract_graph (s : Sym G)
    (p : Family κ (graph s).board.game 3) : Family κ G.board.game 3 := by
  refine Block.unit (T:=∅) (ι:=old (G:=G)) (by norm_num) G.board.ok ?_ p
  intro b hb
  constructor
  · simp only [b.zero,zero_add,one_mul]
    exact b.cap _
  rintro i J _ (rfl : J = G.miss i)
  simp only [Set.empty_union]
  exact (descent (Bound3.of_graph (G:=graph s) hb) i).ge

theorem Graph.extract_reciprocal (G : Graph) {r : ℝ}
    (p : Family κ G.reciprocal.board.game r) : Family κ G.board.game r := by
  intro ε he
  obtain ⟨a,ha⟩ := p ε he
  refine ⟨a,?_⟩
  intro η hη
  obtain ⟨X,Y,_,_,_,_,_,_,F,hx,hv,hy⟩ := ha η hη
  refine ⟨X,Y,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,F,hx,?_,hy⟩
  rintro i J _ (rfl : J = G.miss i) x y hx hy
  apply hv i _ (G.reciprocal.loop i) rfl x y hx
  apply look_eq.mpr
  intro j hj
  apply look_eq.mp hy
  rintro (h|h)
  · exact hj (.inl h)
  exact hj (.inr (.inl h))

theorem Graph.extract_target (G : Graph) (hn : Nonempty G.D)
    (h : 2*(v+1) < u) (hc : u.Coprime (v+1))
    (p : Family κ (G.aboveTwo u v hc).board.game (Goal.value u v)) :
    Family κ G.board.game 3 := by
  unfold aboveTwo at p
  by_cases hz : Goal.rem u v = 0
  · rw [dite_eq_left hz,Goal.integer h hz] at p
    exact G.extract_shift _ (by norm_num) p
  rw [dite_eq_right hz,Goal.interior h] at p
  have hp := Graph.extract_shift _ _ (by unfold rate; positivity) p
  have hi := Goal.small u v
  have ht := Site.extract_fraction (a:=Goal.rem u v) (n:=v) (by omega)
    (G.shift_ne hn _) (Graph.extract_reciprocal _ hp)
  rw [show (Goal.rem u v:ℝ)+2 = 3+((Goal.rem u v-1:ℕ):ℝ) by
    exact_mod_cast (show Goal.rem u v + 2 = 3+(Goal.rem u v-1) by omega)] at ht
  exact G.extract_shift _ (by norm_num) ht

theorem Board.extract_compress (A : Board) (j : ℕ)
    (p : Family κ (A.compress j).game 3) : Family κ A.game 3 := by
  induction j with
  | zero => exact p
  | succ j ih =>
    rw [show A.compress (j+1) = (A.compress j).isolate.doubleAt 0 from
      Function.iterate_succ_apply' ..] at p
    have q := (A.compress j).isolate.extract_double (κ:=κ) 0 (by simpa)
    exact ih ((A.compress j).extract_isolate (by norm_num) (by norm_num at q ⊢; exact q))

theorem Board.extract_symmetric (A : Board) (m b j : ℕ) (hb : 0 < b)
    (h : 2*(v+1) < u) (hc : u.Coprime (v+1))
    (p : Family κ (A.undirected m b j u v hc).board.game (Goal.value u v)) :
    Family κ A.game ((m:ℝ)/b) := by
  let D := A.directedThree m b j
  have hs := (A.symmetricThree m b j).extract_target (A.symmetricThree_ne m b j) h hc p
  have hd := Mirror.extract_graph D (Ports.extract_graph (Mirror.symmetric D) hs)
  refine A.extract_core _ _ hb ((A.core m b).extract_compress j ?_)
  have hp := ((A.core m b).compress j).extract_unicast (κ:=κ) 2
    (by norm_num; exact hd)
  norm_num at hp
  exact hp

end
end RateCut
