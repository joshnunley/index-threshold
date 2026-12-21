import Threshold.RateSimulation

/-! A nonlinear upper bound for the halving construction. -/

namespace RateCut
open Finset Function
open scoped Classical
noncomputable section

namespace Half.Chart

variable {I Q B : Type} [Fintype I] [AddCommGroup Q] {n : ℕ}
  {G : Game I} {c : Chart G n} {F : (I → Q) → B} {x y : Msg I n Q}

lemma send_valid (c : Chart G n) (hf : Valid G F) : Valid (Want G n) (c.send F) := by
  intro p S hp hg x y he ha
  have hz : Inside (x-y) (insert p S) := apart_diff (look_eq.mp ha)
  apply sub_eq_zero.mp
  change (x-y) p = 0
  cases hg with
  | single p => exact solo_decode hf he p (by simpa using hz)
  | separate i => exact separate_decode hf he i hz
  | simulate i J hi h => exact sim_decode hf he hi h hz
  | check l d j =>
    apply test_decode hf he l d j
    intro k hk
    exact hz _ (by have : testAt (n:=n) l d j ∈ Set.range (testAt l d) := ⟨j,rfl⟩
                   grind)
  | first l =>
    have h := (local_basis hf he l (fun k hk => hz _ (by grind))).1
    have h0 : get (x-y) l .diagonal = 0 := hz _ (by simp [w])
    rw [h0,add_zero] at h
    exact h
  | second l =>
    have h := (local_basis hf he l (fun k hk => hz _ (by grind))).2
    have h0 : get (x-y) l .diagonal = 0 := hz _ (by simp [w])
    rw [h0,add_zero] at h
    exact h
  | dl l =>
    have h := (local_basis hf he l (fun k hk => hz _ (by grind))).2
    have h0 : get (x-y) l .second = 0 := hz _ (by simp [w])
    rw [h0,zero_add] at h
    exact h
  | dr l =>
    have h := (local_basis hf he l (fun k hk => hz _ (by grind))).1
    have h0 : get (x-y) l .first = 0 := hz _ (by simp [w])
    rw [h0,zero_add] at h
    exact h

end Half.Chart

namespace Half
variable {I : Type} [Fintype I] {n : ℕ} {G : Game I}

lemma lift (fr : Framed G (2*(n+2))) {r : ℝ} (p : Broadcast G r) :
    Broadcast (Want G n) (1+r/2) := by
  obtain ⟨c⟩ := chart fr
  intro ε he
  obtain ⟨q,k,hq,F,h1,_,hk,hF,hv⟩ := p.possible.send ε he 0
  refine ⟨ZMod q × ZMod q,(ZMod q × ZMod q) × Fin k,
    inferInstance,inferInstance,c.send F,?_,c.send_valid hF,?_⟩
  · rw [Fintype.card_prod,ZMod.card,← pow_two]
    exact Nat.one_lt_pow (by decide) h1
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,ZMod.card,← pow_two,
    vol_prod _ (by positivity) hk,vol_self (Nat.one_lt_pow (by decide) h1)]
  have h := vol_scale q 2 k (by decide)
  norm_num at h
  linarith

theorem up (fr : Framed G (2*(n+2))) (p : Broadcast G (before n)) :
    Broadcast (Want G n) (price n) := by
  rw [show price n = 1 + before n / 2 by unfold price before; ring]
  exact lift fr p

end Half

end
end RateCut
