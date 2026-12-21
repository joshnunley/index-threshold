import Threshold.RateSeparate

/-! Decoding old requests using the old nonlinear decoder. -/

namespace RateCut
open Finset Function
open scoped Classical
noncomputable section

namespace Half.Chart

variable {I Q B : Type} [Fintype I] [AddCommGroup Q] {n : ℕ}
  {G : Game I} {c : Chart G n} {F : (I → Q) → B} {x y : Msg I n Q}

omit [Fintype I] in
lemma ports {z : Msg I n Q} {i : I} {J : Set I}
    (hz : Inside z (insert (dst i) (old '' J))) (j : I) :
    get z (j,true) = 0 ∧
    ∀ a, a ≠ .payload → a ≠ .mate → get z (j,false) a = 0 := by
  constructor
  · exact get_excl hz (fun a => by simp [dst,old,w])
  intro a h k
  exact hz _ (by simp [dst,old,w,h.symm,k])

lemma sim_data {z : Msg I n Q} {i : I} {J : Set I}
    (hz : Inside z (insert (dst i) (old '' J))) (j : I) :
    c.data z j = (z (old j)).2 + (z (dst j)).2 := by
  have hh (p : I) :
      c.put p (inner false (get z (p,false))) =
      Pi.single p ((z (old p)).2 + (z (dst p)).2) := by
    have hv := (ports hz p).2
    have hm (a) (ha : a ≠ origin n) : inner false (get z (p,false)) a = 0 := by
      rcases a with ⟨_|(_|s),t⟩ <;> cases t <;>
        simp [inner,pick,orient,Half.first,second,tail,hv,origin] at ha ⊢
    rw [c.one_spot hm]
    simp [origin,inner,pick,orient,Half.first,hv]
    rfl
  rw [data,Fintype.sum_prod_type]
  simp_rw [Fintype.sum_bool,fun p => (ports hz p).1,inner_zero,put_zero,zero_add,hh]
  rw [Finset.sum_apply,sum_eq_single j]
  · simp
  · intro p _ hp
    exact Pi.single_eq_of_ne (Ne.symm hp) _
  simp

lemma sim_decode (hf : Valid G F) (he : c.send F x = c.send F y)
    {i : I} {J : Set I} (hi : i ∉ J) (hg : G i J)
    (hz : Inside (x-y) (insert (dst i) (old '' J))) :
    (x-y) (dst i) = 0 := by
  have hm (p : I) (hp : p ≠ i) : (x-y) (dst p) = 0 := hz _ (by simp [old,dst,w,hp])
  have ha (p : I) (hp : p ∉ J) : (x-y) (old p) = 0 := hz _ (by simp [old,dst,w,hp])
  apply Prod.ext
  · have h := side_clear he
    rw [side,hz none (by simp [old,dst,w]),zero_add,Fintype.sum_prod_type] at h
    simp_rw [Fintype.sum_bool,fun p => (ports hz p).1,exterior_zero,zero_add] at h
    have hs := congrArg Prod.snd h
    rw [show (∑ j : I, exterior false (get (x-y) (j,false))).2 =
      ∑ j : I, (exterior false (get (x-y) (j,false))).2 by exact (map_sum (AddMonoidHom.snd Q Q) _ _)] at hs
    rw [sum_eq_single i] at hs
    · simp [exterior,pad,orient,(ports hz i).2] at hs
      exact hs
    · intro j _ hj
      have hm' : get (x-y) (j,false) .mate = 0 := hm j hj
      simp [exterior,pad,orient,(ports hz j).2,hm']
    simp
  have hu : Apart (insert i J) (c.data x) (c.data y) := by
    intro j hj
    rw [← sub_eq_zero,← Pi.sub_apply,c.data_sub,sim_data hz,
        ha _ (by grind),hm _ (by grind)]
    simp
  have ht := validAt hf hi hg (congrArg Prod.snd he) hu
  rw [← sub_eq_zero,← Pi.sub_apply,c.data_sub,sim_data hz,ha _ hi] at ht
  simpa using ht

end Half.Chart

end
end RateCut
