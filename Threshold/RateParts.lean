import Mathlib

/-! Elementary partition counting with arbitrary finite samples. -/

namespace RateCut
open Finset Function
open scoped Classical
noncomputable section

variable {Ω P Q R : Type}

def cell (s : Finset Ω) (v : Ω → P) (x : Ω) := s.filter fun y => v y = v x

@[simp] lemma cell_iff {s : Finset Ω} {v : Ω → P} {x y : Ω} :
    y ∈ cell s v x ↔ y ∈ s ∧ v y = v x := by simp [cell]

lemma fiberSum (s : Finset Ω) (v : Ω → P) :
    ∑ a ∈ s.image v, #(s.filter fun x => v x = a) = #s := by
  rw [sum_card_fiberwise_eq_card_filter s (s.image v) v]
  exact congrArg Finset.card (filter_true_of_mem fun _ h => mem_image_of_mem v h)

lemma fiberLower {s t : Finset Ω} {v : Ω → P} {n : ℕ}
    (h : ∀ x ∈ t, n ≤ #(cell s v x)) :
    #(t.image v) * n ≤ #s := by
  calc
    _ = ∑ _a ∈ t.image v, n := by simp
    _ ≤ ∑ a ∈ t.image v, #(s.filter fun x => v x = a) := by
      apply sum_le_sum
      intro a ha
      obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
      exact h x hx
    _ ≤ _ := (sum_card_fiberwise_eq_card_filter s (t.image v) v).trans_le (card_filter_le ..)

lemma fiberUpper {s : Finset Ω} {v : Ω → P} {k n : ℕ}
    (h : ∀ x ∈ s, #(cell s v x) * k ≤ n) :
    #s * k ≤ #(s.image v) * n := by
  calc
    _ = (∑ a ∈ s.image v, #(s.filter fun x => v x = a)) * k := by rw [fiberSum]
    _ ≤ ∑ _a ∈ s.image v, n := by
      rw [sum_mul]
      apply sum_le_sum
      intro a ha
      obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
      exact h x hx
    _ = _ := by simp

lemma fiberLarge (s : Finset Ω) (hs : s.Nonempty) (v : Ω → P) :
    ∃ x ∈ s, #s ≤ #(s.image v) * #(cell s v x) := by
  obtain ⟨a,ha,hmax⟩ := exists_max_image s (fun x => #(cell s v x)) hs
  refine ⟨a,ha,?_⟩
  simpa using fiberUpper (s:=s) (v:=v) (k:=1) (n:=#(cell s v a)) fun x hx =>
    by simpa using hmax x hx

lemma imageOrder {s : Finset Ω} {u : Ω → P} {v : Ω → Q}
    (h : ∀ x ∈ s, ∀ y ∈ s, u x = u y → v x = v y) :
    #(s.image v) ≤ #(s.image u) := by
  let f (z : ↥(s.image v)) := (mem_image.mp z.property).choose
  have hf (z : ↥(s.image v)) : f z ∈ s ∧ v (f z) = z := (mem_image.mp z.property).choose_spec
  let g (z : ↥(s.image v)) : ↥(s.image u) := ⟨u (f z),mem_image_of_mem _ (hf z).1⟩
  suffices Function.Injective g by simpa using Fintype.card_le_of_injective g this
  intro a b he
  apply Subtype.ext
  exact (hf a).2.symm.trans ((h _ (hf a).1 _ (hf b).1 (congrArg Subtype.val he)).trans (hf b).2)

lemma imageFibers {s : Finset Ω} {u : Ω → P} {v : Ω → Q} {w : Ω → R} {k n : ℕ}
    (h : ∀ x ∈ s, ∀ y ∈ s, u x = u y → v x = v y → w x = w y)
    (bound : ∀ x ∈ s, #((cell s u x).image v) * k ≤ n) :
    #(s.image w) * k ≤ #(s.image u) * n := by
  let S := s.image fun x => (u x,v x)
  have hu : S.image Prod.fst = s.image u := by simp [S, image_image,Function.comp_def]
  have hd : #(s.image w) ≤ #S := by
    convert imageOrder (u:=fun x => (u x,v x)) (by
      intro x hx y hy he
      exact h x hx y hy (congrArg Prod.fst he) (congrArg Prod.snd he)) using 1
    unfold S
    congr 2
    exact Subsingleton.elim _ _
  apply (Nat.mul_le_mul_right k hd).trans
  rw [← hu]
  apply fiberUpper
  intro a ha
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
  have hi : cell S Prod.fst (u x,v x) ⊆
      ((cell s u x).image v).image (fun t => (u x,t)) := by
    intro z hz
    obtain ⟨hz,he⟩ := cell_iff.mp hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    change u y = u x at he
    exact mem_image.mpr ⟨v y,mem_image_of_mem _ (cell_iff.mpr ⟨hy,he⟩),by simp [he]⟩
  exact (Nat.mul_le_mul_right _ ((card_le_card hi).trans card_image_le)).trans (bound _ hx)

lemma imageLimit {s : Finset Ω} {u : Ω → P} {v : Ω → Q} {w : Ω → R}
    {a b : ℕ} (t : Finset Ω)
    (h : ∀ x y, w y = w x → v y = v x ∧ u y = u x)
    (lo : ∀ x ∈ s, b ≤ #(cell t w x))
    (x : Ω) (hi : #(cell t u x) ≤ a) :
    #((cell s u x).image v) * b ≤ a := by
  have he : #((cell s u x).image v) ≤ #((cell s u x).image w) := by
    apply imageOrder
    intro i _ j _ hw
    exact (h j i hw).1
  apply (Nat.mul_le_mul_right b he).trans
  apply le_trans _ hi
  apply fiberLower
  intro i hi
  obtain ⟨hi',hiu⟩ := cell_iff.mp hi
  apply le_trans (lo i hi')
  apply card_le_card
  intro z hz
  obtain ⟨hzt,hzw⟩ := cell_iff.mp hz
  exact cell_iff.mpr ⟨cell_iff.mpr ⟨hzt,(h i z hzw).2.trans hiu⟩,hzw⟩

end
end RateCut
