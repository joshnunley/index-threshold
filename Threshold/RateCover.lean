import Threshold.RateStorage

/-! A cover of a finite group by translates of a prescribed subset. -/

namespace RateCut
open Finset Function
open scoped Classical
noncomputable section

/-- One batch of d translations misses a specified word with probability ≤1/2. -/
lemma half_pow {w s d : ℕ} (hpw : 0 < w) (hs : s ≤ w) (hd : w ≤ d*s) :
    2*(w-s)^d ≤ w^d := by
  let a := w-s
  have he (n : ℕ) : a^n * (a+n*s) ≤ (a+s)^n * a := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ,pow_succ]
      calc
        _ ≤ a^n * (a+n*s) * (a+s) := by
          have : 0 ≤ a^n*n*s*s := Nat.zero_le _
          nlinarith
        _ ≤ _ := by
          rw [mul_right_comm ((a+s)^n)]
          exact Nat.mul_le_mul_right _ ih
  by_cases hz : a = 0
  · by_cases hd0 : d = 0
    · subst d
      simp at hd
      omega
    change 2*a^d ≤ _
    simp [hz,hd0]
  have ha : a + s = w := Nat.sub_add_cancel hs
  have hi := he d
  rw [ha] at hi
  apply Nat.le_of_mul_le_mul_right _ (Nat.pos_of_ne_zero hz)
  calc
    _ = a^d * (a+a) := by ring
    _ ≤ _ := (Nat.mul_le_mul_left _ (Nat.add_le_add_left (by omega : a ≤ d*s) a)).trans hi

theorem cover_size {w s h : ℕ} (hs : 0 < s) (hsw : s ≤ w) (hh : w < 2^h) :
    ∃ k : ℕ, 0 < k ∧ k*s ≤ 2*w*h ∧ w*(w-s)^k < w^k := by
  let d := w/s+1
  have hd : w ≤ d*s := by
    have e := Nat.div_add_mod w s
    have r := Nat.mod_lt w hs
    unfold d
    rw [add_mul,one_mul,Nat.mul_comm (w/s)]
    omega
  have hd' : d*s ≤ 2*w := by
    unfold d
    rw [add_mul,one_mul]
    have := Nat.div_mul_le_self w s
    omega
  have h0 : 0 < h := by
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he,pow_zero] at hh
    omega
  refine ⟨d*h,by dsimp [d]; positivity,?_,?_⟩
  · rw [mul_right_comm]
    exact Nat.mul_le_mul_right _ hd'
  rw [pow_mul,pow_mul]
  have hu := Nat.pow_le_pow_left (half_pow (hs.trans_le hsw) hsw hd) h
  rw [mul_pow] at hu
  by_cases he : w = s
  · subst w
    have hp : 0 < d := Nat.succ_pos _
    rw [Nat.sub_self,zero_pow hp.ne',zero_pow h0.ne',mul_zero]
    positivity
  exact (Nat.mul_lt_mul_of_pos_right hh (by have : 0 < w-s := by omega
                                            positivity)).trans_le hu

variable {V : Type} [Fintype V] [AddCommGroup V]

lemma avoid_card (x : V) (s : Finset V) (k : ℕ) :
    #(univ.filter fun f : Fin k → V => ∀ i, x - f i ∉ s) =
      (Fintype.card V - #s)^k := by
  let t := univ \ s
  let z (a : Fin k → ↥t) (i : Fin k) := x - (a i).val
  have he : (univ.filter fun f : Fin k → V => ∀ i, x - f i ∉ s) = univ.image z := by
    ext f
    simp only [mem_filter,mem_univ,true_and,mem_image]
    constructor
    · intro hf
      exact ⟨fun i => ⟨x-f i,mem_sdiff.mpr ⟨mem_univ _,hf i⟩⟩,funext fun i => sub_sub_cancel _ _⟩
    rintro ⟨a,rfl⟩ i
    have h : x - z a i = (a i).val := sub_sub_cancel _ _
    exact h ▸ (mem_sdiff.mp (a i).property).2
  rw [he,card_image_of_injective]
  · simp [t]
  intro a b h
  ext i
  simpa [z] using congrFun h i

lemma covering (s : Finset V) {k : ℕ}
    (hu : Fintype.card V * (Fintype.card V - #s)^k < (Fintype.card V)^k) :
    ∃ f : Fin k → V, ∀ x, ∃ i, x - f i ∈ s := by
  by_contra! hc
  let u (x : V) := univ.filter fun f : Fin k → V => ∀ i, x - f i ∉ s
  have hsub : (univ : Finset (Fin k → V)) ⊆ univ.biUnion u := by
    intro f _
    obtain ⟨x,hx⟩ := hc f
    exact mem_biUnion.mpr ⟨x,mem_univ _,mem_filter.mpr ⟨mem_univ _,hx⟩⟩
  have h := (card_le_card hsub).trans card_biUnion_le
  simp only [u,avoid_card,card_univ,Fintype.card_fun,Fintype.card_fin,
    sum_const,smul_eq_mul] at h
  exact hu.not_ge h

variable {I Q C : Type} {G : Game I}

/-- A broadcast function can be decoded exactly for every request. -/
def Valid (G : Game I) (F : (I → Q) → C) :=
  ∀ i J, i ∉ J → G i J → ∀ x y, F x = F y →
    look (insert i J)ᶜ x = look (insert i J)ᶜ y → x i = y i

lemma Store.relabel {s : Finset (I → Q)} (hs : Store G s) (v : Q ≃ C) :
    Store G (s.image (fun x => v ∘ x)) := by
  intro i J hi hg x hx y hy he
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
  exact congrArg v (hs i J hi hg a ha b hb
    (look_eq.mpr fun j hj => v.injective (look_eq.mp he j hj)))

variable [Fintype I]

lemma Store.cover {s : Finset (I → V)} (hs : Store G s)
    {h : ℕ} (hn : s.Nonempty) (hh : Fintype.card V ^ Fintype.card I < 2^h) :
    ∃ (k : ℕ) (F : (I → V) → Fin k), Valid G F ∧ 0 < k ∧
      k * #s ≤ 2 * Fintype.card V ^ Fintype.card I * h := by
  rw [← Fintype.card_fun] at hh
  obtain ⟨k,hk,hb,hc⟩ := cover_size (card_pos.mpr hn) (card_le_univ s) hh
  obtain ⟨f,hf⟩ := covering s hc
  choose F hF using hf
  refine ⟨k,F,?_,hk,by simpa only [Fintype.card_fun] using hb⟩
  intro i J hi hg x y h e
  have hl : look (insert i J)ᶜ (x-f (F x)) = look (insert i J)ᶜ (y-f (F y)) := by
    apply look_eq.mpr
    intro j hj
    simp only [Pi.sub_apply, h, look_eq.mp e j hj]
  have hu := hs i J hi hg _ (hF x) _ (hF y) hl
  simpa only [Pi.sub_apply,h,sub_left_inj] using hu

end
end RateCut
