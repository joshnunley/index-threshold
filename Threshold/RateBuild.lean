import Threshold.RateExchange

/-! A new cap as a finite graph fragment, with its realization and rank guarantees. -/

namespace RateCut
open Finset Function
open scoped Classical
noncomputable section

namespace Fraction
variable {a b c d x y z n : ℕ} {V W : Type} {r : ℝ}

namespace Cap
variable (P : Cap a b x) (Q : Cap a b y) (R : Cap a b z)

def join (n c : ℕ) (e : x+y+n*z = b+c) (hc : c ≤ x) (hd : c ≤ y) :
    Cap a b c where
  toTest := Test.combine P.toTest Q.toTest R.toTest n
  low := P.join_low Q R e
  high := by
    intro W inst T hW ht
    have hw : 2*b ≤ Nat.card W := by omega
    obtain ⟨L,H,hl,hh,hl',hh',hwk⟩ := arms e hc hd hw T ht
    obtain ⟨v,h0,h1,h2,h3⟩ := path hw hl hh hwk
    obtain ⟨l,lh⟩ := P.high (T ∪ v 0) hW (by rwa [h0])
    obtain ⟨k,kh⟩ := Q.high (T ∪ H) hW hh'
    choose u hu using fun i => R.high _ hW (h3 i)
    let Y : Node P.D Q.D R.D n → Set W
      | .bar i => v i
      | .tip => H
      | .left i => l i
      | .right i => k i
      | .step j i => u j i
    refine ⟨Y,?_⟩
    intro m
    change Node P.D Q.D R.D n at m
    cases m with
    | bar i => exact ⟨h2 i,Set.disjoint_left.mpr fun _ _ h => h⟩
    | tip => exact ⟨hh,h1.symm⟩
    | left i => exact lh i
    | right i => exact kh i
    | step j i => exact hu j i

end Cap
end Fraction

end
end RateCut
