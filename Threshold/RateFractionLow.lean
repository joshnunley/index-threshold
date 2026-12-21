import Threshold.RateFractionData

/-! Lower rate bound and operational contraction at arbitrary fractional thresholds. -/

namespace RateCut
open Finset Function
open scoped Classical
noncomputable section

namespace Fraction
variable {a b c d x y z n : ℕ} {V W : Type} {r : ℝ}

def rate (a b : ℕ) := 2 + (a:ℝ)/b

lemma slack_pos (hb : 0 < b) (h : r ≤ rate a b) : 0 ≤ slack a b r := by
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  unfold slack
  unfold rate at h
  have hw := mul_le_mul_of_nonneg_left h hb'.le
  rw [mul_add,mul_div_cancel₀ _ hb'.ne'] at hw
  linarith

namespace Site
variable {G : Graph} {P : Cap a (n+1) 1}

theorem down (hn : 0 < n) (h : Nonempty G.D)
    (p : (fraction G n P).atMost (rate a (n+1))) :
    G.atMost (a+2:ℝ) := by
  let H := scheme G n
  let u : Site G.D n → H.Wire P.toTest := H.basic P.toTest
  have hi : Injective u := fun _ _ e => Sum.inl.inj e
  have hd : Disjoint (u '' T G.D n) (Set.range (u ∘ src)) := by
    rw [Set.disjoint_left]
    rintro w ⟨z,hz,rfl⟩ ⟨i,e⟩
    have he : src (n:=n) i = z := hi e
    subst z
    simp [T,src] at hz
  have hs : 0 ≤ slack a (n+1) (rate a (n+1)) := slack_pos (by omega) le_rfl
  refine (contract (G:=single G.miss) (P:= (fraction G n P).board.game) (r:=rate a (n+1))
    (hi.comp src_inj) hd (k:=(a+2:ℝ)) (by positivity) (e:=1/((n+1:ℕ):ℝ)) (by positivity)
    (by rw [div_le_iff₀ (by positivity)]; push_cast; linarith [Nat.cast_nonneg (α:=ℝ) n])
    ?_ p.possible).broadcast
  intro f hf
  exact pull_data (data (H.certificate P f hs hf) hs hn rfl h)

theorem low (hn : 0 < n) (h : Nonempty G.D)
    (p : (fraction G n P).atMost r) :
    rate a (n+1) ≤ r := by
  by_contra! he
  have hs := slack_pos (by omega : 0 < n+1) he.le
  obtain ⟨i⟩ := h
  obtain ⟨L⟩ := p.possible.limit
  have ht := (tight ((scheme G n).certificate P L.box hs L.meets) hs hn rfl i).1
  unfold rate at he
  unfold slack at ht
  have h' := mul_lt_mul_of_pos_left he (by positivity : (0:ℝ) < ((n+1:ℕ):ℝ))
  rw [mul_add,mul_div_cancel₀ _ (by positivity : ((n+1:ℕ):ℝ) ≠ 0)] at h'
  linarith

end Site
end Fraction

end
end RateCut
