import Threshold.SymmetricLift
import Threshold.ShiftFields
import Threshold.FieldComparison

/-! Apply every upper step on the same graph as the operational converse.
    The linear premise is on the directed graph reached at three. -/
namespace RateCut
open Frames3
open scoped Classical
noncomputable section

variable {G : Graph} {K : Type} [Field K] {δ r : ℝ} {u v : ℕ}

theorem Frames3.LinearAt.raise {s : ℝ} (p : LinearAt G K r) (h : r ≤ s) : LinearAt G K s := by
  intro ε he
  obtain ⟨N,I,fn,fi,di,hi,hr,hf⟩ := p ε he
  exact ⟨N,I,fn,fi,di,hi,hr.trans (mul_le_mul_of_nonneg_right
    (add_le_add_left h _) (Nat.cast_nonneg _)),hf⟩

theorem Frames3.LinearAt.four_delta (hδ : 0 ≤ δ)
    (p : LinearAt G K (3+δ)) : LinearAt (four G) K (3+3*δ) := by
  intro ε he
  obtain ⟨N,I,fn,fi,di,hi,hr,⟨E⟩⟩ := p (ε/3) (by positivity)
  obtain ⟨M,J,fm,fj,dj,m,hm,hc,hl,hf⟩ := E.toFour
  refine ⟨M,J,fm,fj,dj,by rw [hc]; positivity,?_,hf⟩
  rw [hl,hc,Nat.cast_mul,Nat.cast_mul,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  by_cases h : 3 * Fintype.card I ≤ Fintype.card N
  · rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub h]
    push_cast
    linarith
  rw [Nat.sub_eq_zero_of_le (le_of_not_ge h),mul_zero,add_zero]
  push_cast
  linarith [mul_nonneg (add_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) hδ) he.le)
    (Nat.cast_nonneg (α:=ℝ) (Fintype.card I))]

theorem Graph.aboveTwo_up (hn : Nonempty G.D) (s : Sym G) (h3 : G.Covered 3)
    (h : 2*(v+1) < u) (hc : u.Coprime (v+1)) (hδ : 0 ≤ δ)
    (p : LinearAt G K (3+δ)) : LinearAt (G.aboveTwo u v hc) K (Goal.value u v + δ) := by
  unfold aboveTwo
  split
  · rename_i hz
    rw [Goal.integer h hz,add_right_comm]
    exact p.shift _
  rename_i hz
  have hi := Goal.small u v
  have ha : 1 ≤ Goal.rem u v := by omega
  have hf := h3.shift hn (Goal.rem u v-1)
  rw [show 3+(Goal.rem u v-1) = Goal.rem u v + 2 by omega] at hf
  have hp := p.shift (Goal.rem u v-1)
  rw [Nat.cast_sub ha,Nat.cast_one,show 3+δ+((Goal.rem u v:ℝ)-1) = Goal.rem u v+2+δ by ring] at hp
  have hq := Fraction.Site.reciprocal_up
    (P:=Fraction.penny ha hi (Goal.reduced hc)) (show 0 < v by omega)
    (G.shift_ne hn _) (G.shift_sym s _) hf hp
  rw [Goal.interior h]
  refine (hq.shift _).raise ?_
  have hle : δ / ((v+1:ℕ):ℝ) ≤ δ := div_le_self hδ (by exact_mod_cast (by omega : 1 ≤ v+1))
  linarith

namespace Board
variable (A : Board)

theorem undirected_up (m b j : ℕ) (h : 2*(v+1) < u) (hc : u.Coprime (v+1))
    (hδ : 0 ≤ δ) (p : LinearAt (A.directedThree m b j) K (3+δ)) :
    LinearAt (A.undirected m b j u v hc) K (Goal.value u v+3*δ) :=
  Graph.aboveTwo_up (A.symmetricThree_ne m b j) (degree_four _).1
    (Ports.covered (Mirror.symmetric _)) h hc (by positivity) (p.four_delta hδ)

theorem undirected_any (m b j : ℕ) (h : 2*(v+1) < u) (hc : u.Coprime (v+1))
    (p : Fields.AnyAt (A.directedThree m b j) 3) :
    Fields.AnyAt (A.undirected m b j u v hc) (Goal.value u v) := by
  intro ε he
  obtain ⟨F,f,N,I,fn,fi,di,hi,hr,hf⟩ := p (ε/6) (by positivity)
  have hi' : LinearAt (A.directedThree m b j) F (3+ε/6) := by
    intro η hη
    exact ⟨N,I,fn,fi,di,hi,hr.trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right hη.le) (Nat.cast_nonneg _)),hf⟩
  have ho := A.undirected_up m b j h hc (by positivity) hi' (ε/2) (by positivity)
  rw [show Goal.value u v + 3*(ε/6)+ε/2 = Goal.value u v + ε by ring] at ho
  exact ⟨F,f,ho⟩

end Board
end
end RateCut
