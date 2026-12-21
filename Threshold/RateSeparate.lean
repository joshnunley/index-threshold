import Threshold.RateLocal

/-! Decoding two payloads in a shared local frame. -/

namespace RateCut
open Finset Function
open scoped Classical
noncomputable section

namespace Half.Chart

variable {I Q B : Type} [Fintype I] [AddCommGroup Q] {n : ℕ}
  {G : Game I} {c : Chart G n} {F : (I → Q) → B} {x y : Msg I n Q}

lemma separate_decode (hf : Valid G F) (he : c.send F x = c.send F y)
    (i : I) (hz : Inside (x-y) {old i,w (i,true) .payload}) :
    (x-y) (old i) = 0 := by
  have hx (j : I) (hj : j ≠ i) (b : Bool) : get (x-y) (j,b) = 0 :=
    get_excl hz (by intro a; simp [old,w,hj])
  have hc := data_clear hf he i (fun l h => hx l.1 h l.2)
  have hp := side_clear he
  have ht (b : Bool) (a : Port n) (ha : a ≠ .payload) : get (x-y) (i,b) a = 0 :=
    hz _ (by simp [old,w,ha])
  have h0 := hz none (by simp [old,w])
  rw [side,h0,zero_add,Fintype.sum_prod_type,sum_eq_single i] at hp
  · rw [Fintype.sum_bool] at hp
    rw [data,Fintype.sum_prod_type,sum_eq_single i] at hc
    · rw [Fintype.sum_bool,c.put_add] at hc
      have ha := congrFun hc (c.pt i (origin n))
      rw [c.read] at ha
      change get (x-y) (i,false) .payload = 0
      apply Prod.ext
      · simpa [exterior,orient,pad,ht] using congrArg Prod.fst hp
      simpa [origin,inner,orient,pick,Half.first,ht] using ha
    · intro j _ hj
      simp [hx j hj]
    simp
  · intro j _ hj
    simp [hx j hj]
  simp

end Half.Chart

end
end RateCut
