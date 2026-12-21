import Threshold.RateMask

/-! Preservation at the prescribed integer rate for unrestricted zero-error coding. -/

namespace RateCut
open Finset Function
open scoped Classical
noncomputable section

lemma small_vol {ε : ℝ} (he : 0 < ε) (c : ℕ) :
    ∃ K : ℕ, ∀ q > K, 1 < q → vol q c ≤ ε := by
  obtain ⟨m,hm⟩ := exists_nat_gt (1/ε)
  refine ⟨c^m,?_⟩
  intro q hq hq'
  by_cases hc : c = 0
  · simp [hc,vol]; linarith
  have hx := vol_mono (q:=q) (pow_pos (Nat.pos_of_ne_zero hc) m) hq.le
  rw [vol_pow,vol_self hq'] at hx
  have hm' : 0 < (m:ℝ) := (by positivity : (0:ℝ) < 1/ε).trans hm
  exact le_of_mul_le_mul_left (hx.trans ((div_lt_iff₀ he).mp hm).le) hm'

namespace Clones
variable {I : Type} [Fintype I] {G : Game I} {k : ℕ}

theorem up (hg : Proper G) (p : Broadcast G (k+1:ℝ)) :
    Broadcast (game G k) (k+1:ℝ) := by
  apply Possible.broadcast
  intro ε he
  let d := 2 * Fintype.card I + 1
  have hd : 0 < d := Nat.succ_pos _
  obtain ⟨K,hK⟩ := small_vol (by positivity : 0 < ε/2) (2*d)
  obtain ⟨q,j,fq,F,hq,hqK,hj,hf,hv⟩ := p.possible.send (ε/2) (by positivity) K
  let z := d * max (q^(k+1)) j
  have hz : 0 < z := Nat.mul_pos hd (hj.trans_le (le_max_right _ _))
  let _ : NeZero z := ⟨hz.ne'⟩
  let v : Fin j ↪ ZMod z := Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_fin,ZMod.card]
    exact le_trans (le_max_right _ _) (Nat.le_mul_of_pos_left _ hd)) |>.some
  have hv' : Valid G (v ∘ F) := fun i J hi h x y e => hf _ _ hi h x y (v.injective e)
  have hb : 2 * Fintype.card I * (Fintype.card (ZMod q))^(k+1) ≤ Fintype.card (ZMod z) := by
    simp only [ZMod.card]
    exact Nat.mul_le_mul (Nat.le_succ _) (le_max_left _ _)
  obtain ⟨s,hs,hn,hm⟩ := mask_large hg hv' hb
  refine ⟨ZMod q,inferInstance,s,by simpa [ZMod.card] using hq,hn,hs,?_⟩
  simp only [ZMod.card] at hm ⊢
  have hq0 : 0 < q := by omega
  have h1 := vol_mono (q:=q) (pow_pos hq0 _) hm
  rw [vol_pow,vol_self hq,mul_one,vol_prod _ (Nat.mul_pos (by decide) hz) (card_pos.mpr hn)] at h1
  have h2 : vol q (2*z) ≤ (k:ℝ) + 1 + ε := by
    have h3 : vol q (max (q^(k+1)) j) ≤ (k:ℝ) + 1 + ε/2 := by
      rcases le_total (q^(k+1)) j with h|h
      · rwa [max_eq_right h]
      rw [max_eq_left h,vol_pow,vol_self hq]
      push_cast
      linarith
    unfold z
    rw [← mul_assoc,vol_prod _ (by positivity) (hj.trans_le (le_max_right _ _))]
    linarith [hK q hqK hq]
  linarith

/-- AN's fixed-threshold unicast conversion, proved here including
the existence of sufficient random tables. -/
theorem equiv (hg : Proper G) :
    Broadcast (game G k) (k+1:ℝ) ↔ Broadcast G (k+1:ℝ) :=
  ⟨down,up hg⟩

end Clones

end
end RateCut
