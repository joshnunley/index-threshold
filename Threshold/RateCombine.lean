import Threshold.RatePacket

/-! Combining local pairs of coordinates through an arbitrary encoded input. -/

namespace RateCut
open Finset Function
open scoped Classical
noncomputable section

namespace Half.Chart

variable {I Q B : Type} [Fintype I] [AddCommGroup Q] {n : ℕ}
    {G : Game I} (c : Chart G n)

def side (x : Msg I n Q) : Q × Q :=
  x none + ∑ l : I × Bool, exterior l.2 (get x l)

def data (x : Msg I n Q) : I → Q :=
  ∑ l : I × Bool, c.put l.1 (inner l.2 (get x l))

def send (F : (I → Q) → B) (x : Msg I n Q) :=
  (side x, F (c.data x))

lemma side_sub (x y : Msg I n Q) : side x - side y = side (x-y) := by
  unfold side
  rw [add_sub_add_comm,← sum_sub_distrib]
  simp_rw [exterior_sub]
  rfl

lemma data_sub (x y : Msg I n Q) : c.data x - c.data y = c.data (x-y) := by
  unfold data
  rw [← sum_sub_distrib]
  simp_rw [c.put_sub,inner_sub]
  rfl

variable {c} {F : (I → Q) → B} {x y : Msg I n Q}

lemma side_clear (he : c.send F x = c.send F y) : side (x-y) = 0 := by
  rw [← side_sub]
  exact sub_eq_zero.mpr (congrArg Prod.fst he)

lemma data_clear (hf : Valid G F) (he : c.send F x = c.send F y)
    (i : I) (hx : ∀ l : I × Bool, l.1 ≠ i → get (x-y) l = 0) :
    c.data (x-y) = 0 := by
  rw [← data_sub,sub_eq_zero]
  refine c.recover hf i (congrArg Prod.snd he) ?_
  intro j hj
  suffices c.data (x-y) j = 0 by
    rw [← data_sub,Pi.sub_apply,sub_eq_zero] at this
    exact this
  rw [data,Finset.sum_apply]
  apply sum_eq_zero
  intro l _
  by_cases hl : l.1 = i
  · rw [hl,c.zero_out _ hj]
  rw [hx l hl,inner_zero,c.put_zero]
  rfl

lemma single_clear (hf : Valid G F) (he : c.send F x = c.send F y)
    (l : I × Bool) (hx : ∀ k, k ≠ l → get (x-y) k = 0) :
    inner l.2 (get (x-y) l) = 0 ∧
    (x-y) none + exterior l.2 (get (x-y) l) = 0 := by
  have hc := data_clear hf he l.1 (fun k h => hx k (by rintro rfl; contradiction))
  rw [data,sum_eq_single l] at hc
  · have hp := side_clear he
    rw [side,sum_eq_single l] at hp
    · refine ⟨?_,hp⟩
      ext a
      exact (c.read _ _ _).symm.trans (congrFun hc (c.pt l.1 a))
    · intro k _ hk
      rw [hx k hk,exterior_zero]
    simp
  · intro k _ hk
    rw [hx k hk,inner_zero,c.put_zero]
  simp

def Inside (z : Msg I n Q) (S : Set (Wire I n)) := ∀ p ∉ S, z p = 0

omit [Fintype I] in
lemma get_excl {z : Msg I n Q} {S : Set (Wire I n)}
    (hz : Inside z S) {l : I × Bool} (h : ∀ a, w l a ∉ S) : get z l = 0 :=
  funext fun a => hz _ (h a)

omit [Fintype I] in
lemma apart_diff {S : Set (Wire I n)} (h : Apart S x y) :
    Inside (x-y) S := fun _ h' => sub_eq_zero.mpr (h _ h')

end Half.Chart

end
end RateCut
