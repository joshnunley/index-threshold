import Threshold.RateJoin

/-! The fractional deficit passes through the recursive cap construction. -/

namespace RateCut
open Finset Function
open scoped Classical
noncomputable section

namespace Fraction
variable {a b c d x y z n : ℕ} {V W : Type} {r : ℝ}

namespace Cap
variable (P : Cap a b x) (Q : Cap a b y) (R : Cap a b z)

lemma join_low (e : x+y+n*z = b+c)
    (f : Box V r) (S : Set V) (u : Node P.D Q.D R.D n → V)
    (hs : 0 ≤ slack a b r) (h : (Test.combine P.toTest Q.toTest R.toTest n).Sat f S u) :
    b*f.g S + slack a b r ≤ (b:ℝ)+c := by
  let v := fun i => u (.bar i)
  let t := u .tip
  have hl := P.low f (S ∪ {v 0}) (fun j => u (.left j)) hs (fun j => h (.left j))
  have hr := Q.low f (S ∪ {t}) (fun j => u (.right j)) hs (fun j => h (.right j))
  have hz (i : Fin n) : b*f.g {v i.castSucc,v i.succ} ≤ (b:ℝ)+z := by
    have hw := R.low f ({v i.castSucc} ∪ {v i.succ}) (fun j => u (.step i j))
      hs (fun j => h (.step i j))
    rw [Set.singleton_union] at hw
    linarith
  have ht : f.g {t,v (Fin.last n)} = 2 := by
    have h0 : f.g {t,v (Fin.last n)} = f.g {v (Fin.last n)} + 1 := h .tip
    rw [h0,show f.g {v (Fin.last n)} = 1 from h.one (.bar (Fin.last n))]
    norm_num
  have hw := walk b z v t ht (fun i => h.one (.bar i)) hz
  have hm := f.merge (S ∪ {v 0}) (S ∪ {t}) (U:={v 0,t}) (T:=S) (by grind) (by grind)
  have he : (x:ℝ) + y + n*z = (b:ℝ) + c := by exact_mod_cast e
  linarith only [hl,hr,hs,he,hw,mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg b)]

end Cap
end Fraction

end
end RateCut
