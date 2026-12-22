import Threshold.RateRationalTail
import Threshold.RateFour

/-! The field may change with the tolerance. A comparison at an infimum
    over fields never requires a single optimal characteristic. -/
namespace RateCut
open scoped Classical
noncomputable section

namespace Fields
open Frames3

variable {G : Graph} {I N K L : Type} [Fintype N] [Fintype I] [DecidableEq I]
    {r : ℝ}

theorem same [Field K] [Field L] [Algebra K L] :
    LinearAt G L r ↔ LinearAt G K r := ⟨lin_down,lin_up⟩

theorem prime [Field K] (A : Fitting G N I K) :
    ∃ (p m : ℕ) (_ : Fact (Nat.Prime p)), 0 < m ∧
      Nonempty (Fitting G (N × Fin m) (I × Fin m) (ZMod p)) := by
  rcases CharP.exists K with ⟨n,hn⟩
  rcases CharP.char_is_prime_or_zero K n with hp|hz
  · have : Fact n.Prime := ⟨hp⟩
    let _ := ZMod.algebra K n
    obtain ⟨m,hm,E⟩ := descend (K:=ZMod n) A
    exact ⟨n,m,this,hm,E⟩
  subst n
  let _ := CharP.charP_to_charZero K
  obtain ⟨m,hm,⟨E⟩⟩ := descend (K:=ℚ) A
  obtain ⟨b,hb⟩ := rational_tail E
  obtain ⟨p,hp,hprime⟩ := Nat.exists_infinite_primes b
  have : Fact p.Prime := ⟨hprime⟩
  exact ⟨p,m,this,hm,hb p hp⟩

def Within (G : Graph) (K : Type) [Field K] (r : ℝ) :=
  ∃ (N I : Type) (_ : Fintype N) (_ : Fintype I) (_ : DecidableEq I),
    0 < Fintype.card I ∧ (Fintype.card N:ℝ) ≤ r*Fintype.card I ∧
    Nonempty (Fitting G N I K)

def AnyAt (G : Graph) (r : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ (K : Type) (_ : Field K), Within G K (r+ε)

def PrimeAt (G : Graph) (r : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ (p : ℕ) (_ : Fact (Nat.Prime p)), Within G (ZMod p) (r+ε)

theorem any_iff_prime : AnyAt G r ↔ PrimeAt G r := by
  constructor
  · intro εs ε he
    obtain ⟨K,f,N,I,fn,fi,di,hi,hn,⟨A⟩⟩ := εs ε he
    obtain ⟨p,m,hp,hm,hf⟩ := prime A
    refine ⟨p,hp,N × Fin m,I × Fin m,inferInstance,inferInstance,inferInstance,?_,?_,hf⟩
    · rw [Fintype.card_prod,Fintype.card_fin]; positivity
    rw [Fintype.card_prod,Fintype.card_prod,Nat.cast_mul,Nat.cast_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg _)
  intro hs ε he
  obtain ⟨p,hp,H⟩ := hs ε he
  exact ⟨ZMod p,inferInstance,H⟩

theorem any_broadcast (p : AnyAt G r) : G.atMost r := by
  intro ε he
  obtain ⟨a,ha,J,T,fj,ft,dt,ht,hl,⟨E⟩⟩ := any_iff_prime.mp p ε he
  have hk := Fintype.one_lt_card (α:=ZMod a)
  refine ⟨T → ZMod a,J → ZMod a,inferInstance,inferInstance,E.transmit,?_,E.valid,?_⟩
  · rw [Fintype.card_fun]
    exact Nat.one_lt_pow ht.ne' hk
  rw [Fintype.card_fun,Fintype.card_fun]
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < Fintype.card T by positivity)
  rw [vol_scale _ _ _ ht,vol_pow,vol_self hk,mul_one]
  exact hl

theorem lower [Field K] (p : LinearAt G K r) : G.atMost r :=
  any_broadcast (fun ε he => ⟨K,inferInstance,p ε he⟩)

theorem any_four (p : AnyAt G 3) : AnyAt (four G) 3 := by
  intro ε he
  obtain ⟨F,f,N,I,fn,fi,di,hi,hr,⟨E⟩⟩ := p (ε/3) (by positivity)
  obtain ⟨M,J,fm,fj,dj,m,hm,hc,hl,hf⟩ := E.toFour
  refine ⟨F,f,M,J,fm,fj,dj,by rw [hc]; positivity,?_,hf⟩
  rw [hl,hc,Nat.cast_mul,Nat.cast_mul,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  by_cases h : 3 * Fintype.card I ≤ Fintype.card N
  · rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub h]
    push_cast
    linarith
  rw [Nat.sub_eq_zero_of_le (le_of_not_ge h),mul_zero,add_zero]
  push_cast
  linarith [mul_nonneg he.le (Nat.cast_nonneg (α:=ℝ) (Fintype.card I))]

end Fields
end
end RateCut
