import Threshold.BlockClone
import Threshold.RateThree

/-! Operations on a single linear encoder over the fixed field. -/
namespace RateCut.Board
open Module
open scoped Classical
noncomputable section

variable {K : Type} [Field K] {r : ℝ} {A : Board}

theorem linear_isolate (p : Block.Rate A.game K r) :
    Block.Rate A.isolate.game K (r+1) := by
  intro ε he
  obtain ⟨X,Y,ax,mx,fx,ay,my,fy,F,hx,hf,hs⟩ := p ε he
  let H : (Option A.D → X) →ₗ[K] (Y × X) :=
    { toFun := fun x => (F (x ∘ some), x none)
      map_add' := by
        intro x y
        rw [show (x+y) ∘ some = x ∘ some + y ∘ some from rfl,map_add]
        rfl
      map_smul' := by
        intro a x
        rw [show (a • x) ∘ some = a • (x ∘ some) from rfl,map_smul,RingHom.id_apply]
        rfl }
  refine ⟨X,Y × X,ax,mx,fx,inferInstance,inferInstance,inferInstance,H,hx,?_,?_⟩
  · change Valid A.More H
    intro i J hi hg x y hxy ha
    cases hg with
    | alone => exact congrArg Prod.snd hxy
    | old j J hj hjg =>
      apply validAt hf hj hjg (x:=x ∘ some) (y:=y ∘ some) (congrArg Prod.fst hxy)
      intro t ht
      exact look_eq.mp ha (some t) (by simpa using ht)
  rw [finrank_prod,Nat.cast_add]
  linarith

theorem linear_pad (p : Block.Rate A.game K r) (n : ℕ) :
    Block.Rate (A.pad n).game K (r+n) := by
  induction n with
  | zero => simpa [pad] using p
  | succ n ih =>
    rw [show A.pad (n+1) = (A.pad n).isolate from Function.iterate_succ_apply' ..,
      Nat.cast_succ,← add_assoc]
    exact linear_isolate ih

theorem linear_repeat (p : Block.Rate A.game K r) {n : ℕ} (hn : 0 < n) :
    Block.Rate (A.repeatGame n).game K (n*r) := by
  intro ε he
  obtain ⟨X,Y,ax,mx,fx,ay,my,fy,F,hx,hf,hs⟩ := p (ε/n) (by positivity)
  let H : (Fin n × A.D → X) →ₗ[K] (Fin n → Y) :=
    { toFun := fun x j => F (fun i => x (j,i))
      map_add' := by
        intro x y; funext j
        exact map_add F (fun i => x (j,i)) (fun i => y (j,i))
      map_smul' := by
        intro a x; funext j
        exact map_smul F a (fun i => x (j,i)) }
  refine ⟨X,Fin n → Y,ax,mx,fx,inferInstance,inferInstance,inferInstance,H,hx,?_,?_⟩
  · change Valid (A.Many n) H
    intro i J hi hg x y hxy ha
    cases hg with
    | mk i J j h g =>
      apply validAt hf h g (x:=fun t => x (j,t)) (y:=fun t => y (j,t)) (congrFun hxy j)
      intro t ht
      exact look_eq.mp ha (j,t) (by simpa [others] using ht)
  rw [finrank_pi_fintype]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,Nat.cast_mul]
  have hp := mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg n)
  rwa [← mul_assoc,mul_add,mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)] at hp

end
end RateCut.Board
