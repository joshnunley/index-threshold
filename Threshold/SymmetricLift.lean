import Threshold.BundleSlots
import Threshold.CoverFrames
import Threshold.UndirectedRate

/-! Forward field comparison for every fractional target, after making
    each missing direction reciprocal. -/
namespace RateCut.Fraction
open Frames3
open scoped Classical
noncomputable section
variable {G H : Graph} {N I K : Type} [Fintype N] [Fintype I] [DecidableEq I] [Field K]
    {n a : ℕ} {δ : ℝ}

namespace Dual

def liftFit (s : Sym G) (L : Layout G H.miss n) (E : Fitting G N I K) :
    Fields.Normal H.reciprocal (Ambient N I n) (Width I n) K where
  col := bundleC (H:=H) (Fields.Normal.ofFit E) L
  row := bundleR (H:=H) (Fields.Normal.ofFit E) L
  self := diagonal (H:=H) (Fields.Normal.ofFit E) L s
  zero := edge (H:=H) (Fields.Normal.ofFit E) L s

theorem lift (s : Sym G) (L : Layout G H.miss n) (p : LinearAt G K (a+2+δ)) :
    LinearAt H.reciprocal K (rate a (n+1) + δ/((n+1:ℕ):ℝ)) := by
  intro ε he
  obtain ⟨N,I,fn,fi,di,hi,hr,⟨E⟩⟩ := p ε he
  refine ⟨Ambient N I n,Width I n,inferInstance,inferInstance,inferInstance,?_,?_,
    ⟨(liftFit (H:=H) s L E).fit⟩⟩
  · simp only [Width,Fintype.card_prod,Fintype.card_fin]
    positivity
  have hb : ((n+1:ℕ):ℝ) ≠ 0 := by positivity
  simp only [Ambient,Ext,Width,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,
    Fintype.card_bool,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
  unfold rate
  rw [← Nat.cast_one (R:=ℝ),← Nat.cast_add,← mul_assoc,add_mul,add_mul,add_mul,
    div_mul_cancel₀ _ hb,add_mul _ _ ((n+1:ℕ):ℝ),div_mul_cancel₀ _ hb]
  push_cast
  linarith [mul_nonneg (mul_nonneg he.le (Nat.cast_nonneg n))
    (Nat.cast_nonneg (α:=ℝ) (Fintype.card I))]

end Dual

theorem Site.reciprocal_up {P : Cap a (n+1) 1} (hn : 0 < n) (h : Nonempty G.D)
    (s : Sym G) (hc : G.Covered (a+2)) (p : LinearAt G K (a+2+δ)) :
    LinearAt (Site.fraction G n P).reciprocal K (rate a (n+1) + δ/((n+1:ℕ):ℝ)) := by
  obtain ⟨F⟩ := frames hc.frames
  obtain ⟨R⟩ := Site.roof F hn h
  obtain ⟨L⟩ := arrange P (H:=Site.scheme G n) (R.layout hn) (R.sheltered hn)
  exact Dual.lift (H:=Site.fraction G n P) s L p

end
end RateCut.Fraction
