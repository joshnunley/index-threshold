import Threshold.RateLayout

/-! Alphabet accounting for the new encoder and a choice of local old coordinates. -/

namespace RateCut
open Finset Function
open scoped Classical
noncomputable section

namespace Fraction
variable {a b c d x y z n : ℕ} {V W : Type} {r : ℝ}

variable {G : Graph}

lemma cost {q k : ℕ} (hq : 1 < q) (hk : 0 < k) {ε : ℝ} (he : 0 < ε)
    (hc : vol q k ≤ (a:ℝ)+2+ε) :
    vol (q^(n+1)) (q^(n*2)*k) ≤ rate a (n+1) + ε := by
  have hs : 0 < n+1 := Nat.succ_pos _
  have hp : (0:ℝ) < ((n+1:ℕ):ℝ) := by positivity
  apply le_of_mul_le_mul_right _ hp
  rw [vol_scale _ _ _ hs,vol_prod _ (by positivity) hk,vol_pow,vol_self hq,rate,
      add_mul,add_mul,div_mul_cancel₀ _ hp.ne']
  push_cast
  linarith [mul_nonneg (Nat.cast_nonneg n) he.le]

lemma Layout.up {H : Graph} (L : Layout G H.miss n)
    (p : G.atMost (a+2:ℝ)) : H.atMost (rate a (n+1)) := by
  intro ε he
  obtain ⟨q,k,hq,F,h1,_,hk,hf,hv⟩ := p.possible.send ε he 0
  refine ⟨Fin (n+1) → ZMod q,(Fin n × Bool → ZMod q) × Fin k,inferInstance,
    inferInstance,L.send F,?_,L.valid hf,?_⟩
  · rw [Fintype.card_fun,Fintype.card_fin,ZMod.card]
    exact Nat.one_lt_pow (by omega) h1
  simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,ZMod.card]
  exact cost h1 hk he hv

/-- A choice of an old-input frame and two distinct coordinates inside it. -/
structure Frames (G : Graph) (a : ℕ) where
  space : G.D → Set G.D
  alt : G.D → G.D
  card : ∀ i, (space i).ncard = a+2
  self : ∀ i, i ∈ space i
  other : ∀ i, alt i ∈ space i
  diff : ∀ i, alt i ≠ i
  decode : ∀ i, Forces G (space i) (space i)

lemma frames (hf : Framed (single G.miss) (a+2)) : Nonempty (Frames G a) := by
  choose S hs hc h using hf
  have hx (i) : ∃ j ∈ S i, j ≠ i := by
    by_contra! hn
    have hu : S i ⊆ {i} := fun j hj => hn j hj
    have ht := Set.ncard_le_ncard hu
    rw [Set.ncard_singleton,hc] at ht
    omega
  choose alt ho hd using hx
  exact ⟨S,alt,hc,hs,ho,hd,fun i _ _ _ hv _ _ he hp j _ =>
    congrFun (h i hv he hp) j⟩

end Fraction

end
end RateCut
