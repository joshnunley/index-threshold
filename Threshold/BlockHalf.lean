import Threshold.BlockRate
import Threshold.RateDecode

/-! The halving encoder of §4 is itself linear over the given field. -/
namespace RateCut
open Module
open scoped Classical
noncomputable section

namespace Half
variable {X I K Y : Type} [Field K] [AddCommGroup X] [Module K X]
    [AddCommGroup Y] [Module K Y] {n : ℕ} {G : Game I}

lemma inner_smul (b : Bool) (a : K) (x : Packet n X) :
    inner b (a • x) = a • inner b x := by
  funext ⟨j,t⟩
  rcases j with _|(_|j) <;> cases b <;> cases t <;>
    simp [inner,first,second,tail,pick,orient,smul_add]

lemma exterior_smul (b : Bool) (a : K) (x : Packet n X) :
    exterior b (a • x) = a • exterior b x := by
  cases b <;> ext <;> simp [exterior,pad,orient,smul_add]

namespace Chart
variable (c : Chart G n)

lemma put_smul (i : I) (x : Axis n → X) (a : K) :
    c.put i (a • x) = a • c.put i x := by
  funext j
  by_cases h : j ∈ Set.range (c.pt i)
  · obtain ⟨t,rfl⟩ := h
    simp
  simp [c.zero_out _ h]

variable [Fintype I]

lemma data_smul (a : K) (x : Msg I n X) : c.data (a • x) = a • c.data x := by
  unfold data
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  rw [show get (a • x) l = a • get x l from rfl,inner_smul,put_smul]

lemma side_smul (a : K) (x : Msg I n X) : side (a • x) = a • side x := by
  unfold side
  rw [smul_add,Finset.smul_sum]
  apply congrArg₂ (· + ·) rfl
  refine Finset.sum_congr rfl (fun l _ => ?_)
  exact exterior_smul l.2 a (get x l)

def encode (F : (I → X) →ₗ[K] Y) : Msg I n X →ₗ[K] (X × X) × Y where
  toFun := c.send F
  map_add' x y := by
    have h1 := side_sub (x+y) y
    have h2 := c.data_sub (x+y) y
    rw [add_sub_cancel_right] at h1 h2
    rw [sub_eq_iff_eq_add] at h1 h2
    simp only [send,h1,h2,map_add]
    rfl
  map_smul' a x := by
    simp only [send,side_smul,data_smul,map_smul,RingHom.id_apply]
    rfl

end Chart

theorem linear [Fintype I] {r : ℝ} (fr : Framed G (2*(n+2))) (p : Block.Rate G K r) :
    Block.Rate (Want G n) K (1+r/2) := by
  obtain ⟨c⟩ := chart fr
  intro ε he
  obtain ⟨X,Y,ax,mx,fx,ay,my,fy,F,hx,hf,hr⟩ := p (2*ε) (by positivity)
  refine ⟨X × X,(X × X) × Y,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,inferInstance,c.encode F,?_,c.send_valid hf,?_⟩
  · rw [finrank_prod]; positivity
  rw [finrank_prod,finrank_prod]
  push_cast
  linarith

end Half
end
end RateCut
