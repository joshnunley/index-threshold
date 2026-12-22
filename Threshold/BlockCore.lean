import Threshold.BlockShift

/-! Propagate excess through the finite integer reduction. -/
namespace RateCut
open Module
open scoped Classical
noncomputable section

variable {K I : Type} [Field K] {G : Game I} {r s δ : ℝ}

lemma Block.Rate.raise (p : Block.Rate G K r) (h : r ≤ s) : Block.Rate G K s := by
  intro ε he
  obtain ⟨X,Y,ax,mx,fx,ay,my,fy,F,hx,hf,hs⟩ := p ε he
  exact ⟨X,Y,ax,mx,fx,ay,my,fy,F,hx,hf,hs.trans
    (mul_le_mul_of_nonneg_right (add_le_add_left h _) (Nat.cast_nonneg _))⟩

namespace Board
variable {A : Board} {n m b : ℕ}

theorem linear_reduce (hδ : 0 ≤ δ)
    (p : Block.Rate A.game K (n+3+δ)) :
    Block.Rate (A.reduce n).game K (3+δ) := by
  induction n using Nat.strong_induction_on generalizing A with
  | h n ih =>
    by_cases hz : n = 0
    · subst n
      have e : A.reduce 0 = A := by rw [reduce]; simp
      rw [e]; simpa using p
    have e : A.reduce n = ((A.pad (1-n%2)).doubleAt (n/2)).reduce (n/2) := by
      rw [reduce]; simp [hz]
    rw [e]
    have h : 2 * (((n/2:ℕ):ℝ)+2) = (n:ℝ)+3+((1-n%2:ℕ):ℝ) := by
      exact_mod_cast (show 2*(n/2+2) = n+3+(1-n%2) by omega)
    have hp := linear_pad p (1-n%2)
    have hd := linear_double hp (n:=n/2) (by unfold Half.before; linarith)
    exact ih _ (by omega) (hd.raise (by linarith))

/-- The input can be empty and m can vanish. Only the denominator must be positive. -/
theorem linear_core (hb : 0 < b) (hδ : 0 ≤ δ)
    (p : Block.Rate A.game K ((m:ℝ)/b+δ)) :
    Block.Rate (A.core m b).game K (3+b*δ) := by
  have hp := linear_pad (linear_repeat p hb) 3
  rw [mul_add,mul_div_cancel₀ _ (by positivity : (b:ℝ) ≠ 0)] at hp
  apply linear_reduce (by positivity)
  convert hp using 1
  push_cast
  ring

theorem linear_send (K : Type) [Field K] (A : Board) :
    Block.Rate A.game K (Fintype.card A.D) := by
  intro ε he
  refine ⟨K,A.D → K,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,LinearMap.id,?_,?_,?_⟩
  · simp
  · intro i J _ _ x y h _
    exact congrFun h i
  rw [finrank_pi,finrank_self,Nat.cast_one,mul_one]
  exact le_add_of_nonneg_right he.le

end Board
end
end RateCut
