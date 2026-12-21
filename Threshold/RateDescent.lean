import Threshold.RateBuild

/-! For any reduced fraction a/b strictly between zero and one, construct a cap of 1/b. -/

namespace RateCut
open Finset Function
open scoped Classical
noncomputable section

namespace Fraction
variable {a b c d x y z n : ℕ} {V W : Type} {r : ℝ}

lemma remainder {m : ℕ} (hc : 0 < c) (h : ¬c ∣ m) :
    0 < c-m%c ∧ c-m%c < c ∧ c + (m/c)*c = m + (c-m%c) := by
  have h0 := Nat.mod_lt m hc
  have h1 := mt Nat.dvd_of_mod_eq_zero h
  have h2 := Nat.mod_add_div m c
  rw [Nat.mul_comm c (m/c)] at h2
  omega

def refineCap (hab : a < b) (hco : a.Coprime b)
    (c : ℕ) (hc : 0 < c) (hca : c ≤ a) (P : Cap a b c) : Cap a b 1 :=
  if h : c = 1 then h ▸ P
  else if hd : c ∣ b then
    have hn : ¬c ∣ b-a := by
      intro he
      have ha : c ∣ a := by
        have h' := Nat.dvd_sub hd he
        rwa [show b - (b-a) = a by omega] at h'
      exact h (Nat.eq_one_of_dvd_coprimes hco ha hd)
    let d := c-(b-a)%c
    have h1 := remainder hc hn
    have h2 : a+c+((b-a)/c)*c = b+d := by unfold d; omega
    refineCap hab hco d h1.1 (h1.2.1.le.trans hca)
      ((base a b).join P P _ d h2 (h1.2.1.le.trans hca) h1.2.1.le)
  else
    let d := c-b%c
    have h1 := remainder hc hd
    have h2 : c+c+(b/c-1)*c = b+d := by
      have hl : 1 ≤ b/c := (Nat.le_div_iff_mul_le hc).mpr (by omega)
      rw [Nat.sub_mul,one_mul]
      have hu := Nat.mul_le_mul_right c hl
      rw [one_mul] at hu
      unfold d
      omega
    refineCap hab hco d h1.1 (h1.2.1.le.trans hca)
      (P.join P P _ d h2 h1.2.1.le h1.2.1.le)
termination_by c
decreasing_by all_goals exact h1.2.1

def penny (ha : 0 < a) (hab : a < b) (hco : a.Coprime b) : Cap a b 1 :=
  refineCap hab hco a ha le_rfl (base a b)

end Fraction

end
end RateCut
