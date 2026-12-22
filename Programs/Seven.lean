import Programs.Tensor

/-! Two graphs on the same 63 vertices that together miss every pair. In one the linear rate is 7
    over fields of characteristic two and 9 over all others. In the other it is the reverse. Hence
    the disjoint union has linear rate 16 over every field, while its unrestricted rate is at
    most 14.

    A vertex is a nonempty proper subset of even size of eight points, up to complement. We use
    the set that avoids the last point. It is given by its first six points, as the binary digits
    of a number from 1 to 63. The size of the common part of two sets is even or odd. -/

namespace RateCut.Optima

section Data

/-- The number of points among the first six. -/
def ones (x : ℕ) : ℕ := x%2 + x/2%2 + x/4%2 + x/8%2 + x/16%2 + x/32%2

/-- Membership of the first seven points. -/
def mem (x t : ℕ) : ℕ := if t = 6 then ones x % 2 else x / 2^t % 2

/-- A vector of eight integers with sum zero, without its last entry. It is a difference of two
    unit vectors if the set or its complement has two elements, and it has entries 1 and -1 if the
    set has four elements. -/
def root (x t : ℕ) : ℤ :=
  if ones x + ones x % 2 = 4 then 2*mem x t - 1 else
    if ones x + ones x % 2 = 6 then 1 - mem x t else mem x t * (1 - 2*ones (x % 2^t))

/-- The entry minus the last one. -/
def lift (x t : ℕ) : ℤ := root x t +
  (root x 0 + root x 1 + root x 2 + root x 3 + root x 4 + root x 5 + root x 6)

/-- The scalar product of the two vectors. -/
def inner (x y : ℕ) : ℤ := lift x 0 * root y 0 + lift x 1 * root y 1 + lift x 2 * root y 2 +
  lift x 3 * root y 3 + lift x 4 * root y 4 + lift x 5 * root y 5 + lift x 6 * root y 6

/-- A digit of the second set, corrected by the last of its points. -/
def turn (y t : ℕ) : ℕ := y / 2^t % 2 + ones y

/-- The number of common points modulo two. -/
def meets (x y : ℕ) : ℕ := x/2^0%2 * turn y 0 + x/2^1%2 * turn y 1 + x/2^2%2 * turn y 2 +
  x/2^3%2 * turn y 3 + x/2^4%2 * turn y 4 + x/2^5%2 * turn y 5

/-- Nine classes of seven sets, with even common parts inside each class. -/
def frames : List ℕ := [
    4,6,0,5,1,2,8,1,3,4,4,0,1,7,0,3,5,1,7,6,5,
    6,1,2,3,1,8,8,7,2,1,2,6,3,6,4,4,2,7,5,7,8,
    3,5,8,4,4,0,8,3,0,7,6,8,6,2,5,7,3,0,5,2,0]

/-- For each set, its places in a list of 36 families of seven sets. In each family any two sets
    have an odd common part. -/
def stars : List (List ℕ) := [
    [2,17,18,21],[5,6,17,35],[18,27,31,32],[21,30,34,35],[9,18,27,31],[0,15,19,25],[24,28,29,33],[2,3,6,7],
    [9,18,23,27],[3,4,15,33],[10,19,24,28],[25,29,30,34],[0,4,5,8],[23,27,28,32],[7,8,10,28],[17,22,26,35],
    [13,18,22,31],[19,28,32,33],[9,15,16,24],[16,25,29,34],[0,1,5,6],[1,2,13,31],[17,26,30,35],[7,13,23,26],
    [4,5,16,34],[16,21,25,34],[10,16,17,25],[0,1,4,5],[0,3,4,8],[22,27,31,35],[11,12,14,20],[1,2,5,6],
    [9,10,12,18],[10,19,28,32],[15,20,24,33],[0,1,12,30],[11,20,25,29],[11,20,29,33],[20,29,33,34],[4,10,20,23],
    [26,30,31,35],[12,21,26,30],[1,2,6,7],[9,11,17,26],[2,3,7,8],[6,7,9,27],[13,14,16,22],[1,16,20,26],
    [14,23,27,32],[12,13,15,21],[14,15,17,23],[10,11,13,19],[14,19,23,32],[13,22,31,35],[3,4,7,8],[12,21,30,34],
    [2,3,14,32],[6,12,22,25],[0,8,11,29],[3,9,19,22],[15,24,28,33],[8,14,18,24],[5,11,21,24]]

def frame (x : ℕ) : ℕ := frames.getD (x-1) 0
def star (x i : ℕ) : ℕ := (stars.getD (x-1) []).getD i 0

lemma self_table : ∀ v : Fin 63, (inner (v+1) (v+1) = 2 ∨ inner (v+1) (v+1) = 8) ∧
    meets (v+1) (v+1) % 2 = 0 := by decide +kernel

lemma inner_table : ∀ v w : Fin 63, v ≠ w → meets (v+1) (w+1) % 2 = 0 →
    inner (v+1) (w+1) = 0 := by decide +kernel

lemma frame_table : ∀ v w : Fin 63, v ≠ w → frame (v+1) = frame (w+1) →
    meets (v+1) (w+1) % 2 = 0 := by decide +kernel

lemma frame_small : ∀ v : Fin 63, frame (v+1) < 9 := by decide +kernel

lemma star_small : ∀ (v : Fin 63) (i : Fin 4), star (v+1) i < 36 := by decide +kernel

lemma star_apart : ∀ (v : Fin 63) (i j : Fin 4), star (v+1) i = star (v+1) j → i = j := by
  decide +kernel

lemma star_table : ∀ v w : Fin 63, v ≠ w → meets (v+1) (w+1) % 2 = 0 →
    ∀ i j : Fin 4, star (v+1) i ≠ star (w+1) j := by decide +kernel

end Data

open Finset Function Module Frames3 Block
open scoped Classical
noncomputable section

/-- Two sets are joined in the missing graph if their common part is even. -/
def evens : Graph where
  D := Fin 63
  miss v := {w | v ≠ w ∧ meets (v+1) (w+1) % 2 = 0}
  loop _ h := h.1 rfl

/-- Two sets are joined in the missing graph if their common part is odd. -/
def odds : Graph where
  D := Fin 63
  miss v := {w | v ≠ w ∧ ¬ meets (v+1) (w+1) % 2 = 0}
  loop _ h := h.1 rfl

variable (K : Type) [Field K]

lemma evens_seven (h2 : (2:K) ≠ 0) : Sends evens K 7 1 := by
  have key (v w : Fin 63) : ∑ t : Fin 7, ((lift (v+1) t : ℤ):K) * ((root (w+1) t : ℤ):K) =
      ((inner (v+1) (w+1) : ℤ):K) := by
    rw [Fin.sum_univ_seven]
    unfold inner
    push_cast
    rfl
  refine Sends.vectors (N:=Fin 7) (fun (v : Fin 63) t => ((lift (v+1) t : ℤ):K))
    (fun (v : Fin 63) t => ((root (v+1) t : ℤ):K)) (fun v => ?_) fun v w hw => ?_
  · rw [key v v]
    rcases (self_table v).1 with h|h <;> rw [h]
    · exact_mod_cast h2
    have : ((8:ℤ):K) = 2^3 := by norm_num
    rw [this]
    exact pow_ne_zero 3 h2
  rw [key v w,inner_table v w hw.1 hw.2,Int.cast_zero]

lemma odds_seven (h2 : (2:K) = 0) : Sends odds K 7 1 := by
  have key (v w : Fin 63) : ∑ t : Fin 7,
      (Fin.cons 1 (fun t : Fin 6 => (((v+1)/2^t.val%2 : ℕ):K)) : Fin 7 → K) t *
        (Fin.cons 1 (fun t : Fin 6 => ((turn (w+1) t : ℕ):K)) : Fin 7 → K) t =
      1 + ((meets (v+1) (w+1) : ℕ):K) := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ,mul_one]
    rw [Fin.sum_univ_six]
    unfold meets
    push_cast
    rfl
  have parity (n : ℕ) : ((n:ℕ):K) = ((n%2:ℕ):K) := by
    conv_lhs => rw [← Nat.div_add_mod n 2]
    push_cast
    rw [h2,zero_mul,zero_add]
  refine Sends.vectors (N:=Fin 7)
    (fun (v : Fin 63) => Fin.cons 1 (fun t : Fin 6 => (((v+1)/2^t.val%2 : ℕ):K)))
    (fun (v : Fin 63) => Fin.cons 1 (fun t : Fin 6 => ((turn (v+1) t : ℕ):K)))
    (fun v => ?_) fun (v : Fin 63) (w : Fin 63) hw => ?_
  · rw [key v v,parity,(self_table v).2]
    simp
  have odd : meets (v+1) (w+1) % 2 = 1 := by
    have : ¬ meets (v+1) (w+1) % 2 = 0 := hw.2
    omega
  rw [key v w,parity,odd,Nat.cast_one,one_add_one_eq_two,h2]

lemma odds_nine : Sends odds K 9 1 := by
  let f (v : Fin 63) : Fin 9 := ⟨frame (v+1),frame_small v⟩
  have key (v w : Fin 63) : ∑ t : Fin 9, (if t = f v then (1:K) else 0) * (if t = f w then 1 else 0) =
      if f v = f w then 1 else 0 := by
    simp [eq_comm]
  refine Sends.vectors (N:=Fin 9) (fun (v : Fin 63) t => if t = f v then (1:K) else 0)
    (fun (v : Fin 63) t => if t = f v then (1:K) else 0) (fun v => ?_) fun v w hw => ?_
  · rw [key v v]
    simp
  rw [key v w,ite_eq_right fun e => hw.2 (frame_table v w hw.1 (congrArg Fin.val e))]

lemma evens_nine : Sends evens K 36 4 := by
  let f (v : Fin 63) (i : Fin 4) : Fin 36 := ⟨star (v+1) i,star_small v i⟩
  let C (v : Fin 63) : Matrix (Fin 36) (Fin 4) K := Matrix.of fun t i => if t = f v i then 1 else 0
  have key (v w : Fin 63) (i j : Fin 4) :
      ((C v).transpose * C w) i j = if f v i = f w j then 1 else 0 := by
    simp [C,Matrix.mul_apply,eq_comm]
  let E : Fitting evens (Fin 36) (Fin 4) K :=
    { col := C
      row := fun v => (C v).transpose
      self := fun v => by
        have : (C v).transpose * C v = 1 := by
          ext i j
          rw [key v v,Matrix.one_apply]
          refine if_congr ⟨fun e => star_apart v i j (congrArg Fin.val e),fun e => e ▸ rfl⟩ rfl rfl
        rw [this,Matrix.det_one]
        exact isUnit_one
      zero := fun v w hw => by
        ext i j
        rw [key v w,ite_eq_right fun e => star_table v w hw.1 hw.2 i j (congrArg Fin.val e)]
        rfl }
  simpa using Sends.fit E

lemma Sends.free {G : Graph} {K : Type} [Field K] {a : ℕ} (h : Sends G K a 1) : G.atMost a :=
  Fields.lower (K:=K) (linear_sends.mpr fun ε he => ⟨a,1,one_pos,by simp [he.le],h⟩)

variable {K}

lemma cover_pairs (v w : Fin 63) (h : v ≠ w) : w ∈ evens.miss v ∨ w ∈ odds.miss v := by
  by_cases e : meets (v+1) (w+1) % 2 = 0
  · exact .inl ⟨h,e⟩
  exact .inr ⟨h,e⟩

lemma both_bound {a b d e : ℕ} (h : Sends evens K a d) (k : Sends odds K b e) :
    63*(d*e) ≤ a*b := by
  have := product_bound (V:=Fin 63) (hs:=evens.loop) (ht:=odds.loop) cover_pairs h k
  rwa [Fintype.card_fin] at this

/-- One graph has linear rate 16 over every field and unrestricted rate at most 14. -/
theorem exists_gap : ∃ J : Graph,
    (∀ (K : Type) [Field K], ∃ b, 0 < b ∧ Sends J K (16*b) b) ∧
    (∀ (K : Type) [Field K] (a d : ℕ), Sends J K a d → 16*d ≤ a) ∧ J.atMost 14 := by
  refine ⟨pair evens odds,fun K _ => ⟨4,by norm_num,?_⟩,fun K _ a d h => ?_,?_⟩
  · by_cases h2 : (2:K) = 0
    · exact (evens_nine K).join ((odds_seven K h2).scale 4)
    exact ((evens_seven K h2).scale 4).join ((odds_nine K).scale 4)
  · obtain ⟨x,y,hx,hy,rfl⟩ := h.split
    by_cases h2 : (2:K) = 0
    · have := both_bound hx (odds_seven K h2)
      have := both_bound (evens_nine K) hy
      omega
    have := both_bound hx (odds_nine K)
    have := both_bound (evens_seven K h2) hy
    omega
  have h := atMost_pair (evens_seven ℚ two_ne_zero).free
    (odds_seven (ZMod 2) (by decide)).free
  rwa [show ((7:ℕ):ℝ)+((7:ℕ):ℝ) = 14 by norm_num] at h

end
end RateCut.Optima
