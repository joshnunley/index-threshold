import Threshold.RankFraction

/-! The ordinary directed layout itself is linear over every coefficient
    field. The excess estimate avoids requiring a single optimizing field. -/
namespace RateCut.Fraction
open Module Block
open scoped Classical
noncomputable section

variable {K X Y : Type} [Field K] [AddCommGroup X] [Module K X]
    [AddCommGroup Y] [Module K Y] {G H : Graph} {a n : ℕ} {δ : ℝ}
    (L : Layout G H.miss n)

def Layout.rawLinear (K X : Type) [Field K] [AddCommGroup X] [Module K X] :
    (H.D → Fin (n+1) → X) →ₗ[K] (Axis G.D n → X) where
  toFun := L.raw
  map_add' := by
    intro x y
    funext j
    simp only [raw,Pi.add_apply]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p _
    unfold place
    split <;> simp
  map_smul' := by
    intro c x
    funext j
    simp only [raw,Pi.smul_apply,RingHom.id_apply,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro p _
    unfold place
    split <;> simp

def Layout.sendLinear (F : (G.D → X) →ₗ[K] Y) :
    (H.D → Fin (n+1) → X) →ₗ[K] ((Fin n × Bool → X) × Y) where
  toFun := L.send F
  map_add' := by
    intro x y
    have he : L.raw (x+y) = L.raw x + L.raw y := map_add (L.rawLinear K X) x y
    have ho : L.old (x+y) = L.old x + L.old y := funext fun i => congrFun he (.inr i)
    exact Prod.ext (funext fun j => congrFun he (.inl j)) (by
      change F (L.old (x+y)) = F (L.old x) + F (L.old y)
      rw [ho,map_add])
  map_smul' := by
    intro c x
    have he : L.raw (c • x) = c • L.raw x := map_smul (L.rawLinear K X) c x
    have ho : L.old (c • x) = c • L.old x := funext fun i => congrFun he (.inr i)
    exact Prod.ext (funext fun j => congrFun he (.inl j)) (by
      change F (L.old (c • x)) = c • F (L.old x)
      rw [ho,map_smul])

include L in
theorem Layout.linear_up (hd : 0 ≤ δ) (p : Rate G.board.game K (a+2+δ:ℝ)) :
    Rate H.board.game K (rate a (n+1)+δ) := by
  intro ε he
  obtain ⟨X,Y,_,_,_,_,_,_,F,hx,hv,hy⟩ := p ε he
  refine ⟨(Fin (n+1) → X),((Fin n × Bool → X) × Y),inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,inferInstance,L.sendLinear F,?_,L.valid hv,?_⟩
  · simp only [finrank_pi_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
    positivity
  rw [finrank_prod]
  simp only [finrank_pi_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_prod,
    Fintype.card_bool,Fintype.card_fin,smul_eq_mul,Nat.cast_add,Nat.cast_mul]
  rw [← mul_assoc (rate _ _ + δ + ε),rate]
  push_cast
  simp only [add_mul,div_mul_cancel₀ _ (by positivity : (n:ℝ)+1 ≠ 0)]
  have h : 0 ≤ (n:ℝ)*(δ+ε)*finrank K X := by positivity
  linarith only [h,hy]

theorem Site.linear_up {P : Cap a (n+1) 1} (hn : 0 < n) (h : Nonempty G.D)
    (hf : Framed (single G.miss) (a+2)) (hd : 0 ≤ δ)
    (p : Rate G.board.game K (a+2+δ:ℝ)) :
    Rate (Site.fraction G n P).board.game K (rate a (n+1)+δ) := by
  obtain ⟨F⟩ := frames hf
  obtain ⟨R⟩ := Site.roof F hn h
  obtain ⟨A⟩ := arrange P (H:=Site.scheme G n) (R.layout hn) (R.sheltered hn)
  exact Layout.linear_up (H:=Site.fraction G n P) A hd p

end
end RateCut.Fraction
