import Threshold.RateParts

/-! Random tables via finite counting. A chosen table avoids all prescribed collisions on at least half of the sample. -/

namespace RateCut
open Finset Function
open scoped Classical
noncomputable section

variable {Y Z : Type} [Fintype Y] [Fintype Z] [AddCommGroup Z]

def conflict (x y : Y) (z : Z) := univ.filter fun f : Y → Z => x ≠ y ∧ f x - f y = z

lemma conflict_le (x y : Y) (z : Z) :
    Fintype.card Z * #(conflict x y z) ≤ Fintype.card (Y → Z) := by
  by_cases h : x = y
  · simp [conflict,h]
  have hs : ∀ a : Z, #(univ.filter fun f : Y → Z => f x - f y = a) =
      #(conflict x y z) := by
    intro a
    let u (b : Z) (f : Y → Z) := update f x (f x + b)
    have inv : ∀ b f, u (-b) (u b f) = f := by
      intro b f
      ext t
      by_cases ht : t = x
      · subst t; simp [u]
      simp [u,ht]
    apply card_bij' (fun f _ => u (z-a) f) (fun f _ => u (-(z-a)) f) _ _
      (fun f _ => inv _ f) (fun f _ => by simpa using inv (-(z-a)) f)
    · intro f hf
      have he := (mem_filter.mp hf).2
      refine mem_filter.mpr ⟨mem_univ _,h,?_⟩
      simp only [u,update_self,update_of_ne (Ne.symm h)]
      rw [← he]
      abel
    intro f hf
    have he := (mem_filter.mp hf).2.2
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    simp only [u,update_self,update_of_ne (Ne.symm h)]
    rw [← he]
    abel
  have t := Finset.sum_card_fiberwise_eq_card_filter univ univ
    (fun f : Y → Z => f x - f y)
  simpa [hs] using t.le

variable {Ω B : Type} [Fintype Ω] [Fintype B]

theorem tables (u v : Ω → B → Y) (c : Ω → B → Z)
    (hb : 2 * Fintype.card B ≤ Fintype.card Z) :
    ∃ (f : Y → Z) (s : Finset Ω), Fintype.card Ω ≤ 2 * #s ∧
    ∀ x ∈ s, ∀ b, f (u x b) - f (v x b) = c x b → u x b = v x b := by
  let U (x : Ω) := univ.biUnion fun b => conflict (u x b) (v x b) (c x b)
  have hl (x : Ω) : 2 * #(U x) ≤ Fintype.card (Y → Z) := by
    apply Nat.le_of_mul_le_mul_left _ (Fintype.card_pos (α:=Z))
    rw [mul_left_comm]
    calc
      _ ≤ 2 * (Fintype.card Z * ∑ b, #(conflict (u x b) (v x b) (c x b))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ card_biUnion_le)
      _ ≤ 2 * (∑ _b : B, Fintype.card (Y → Z)) := by
        rw [mul_sum]
        exact Nat.mul_le_mul_left _ (sum_le_sum fun _ _ => conflict_le ..)
      _ ≤ _ := by
        rw [sum_const,card_univ,smul_eq_mul,← mul_assoc]
        exact Nat.mul_le_mul_right _ hb
  let good (f : Y → Z) := univ.filter fun x => f ∉ U x
  have hv : ∑ f, #(good f) = ∑ x, #(univ \ U x) := by
    simp only [good,card_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    rw [← card_filter]
    congr 1
    ext f
    simp
  have hg : ∃ f, Fintype.card Ω ≤ 2 * #(good f) := by
    by_contra! hx
    have h : ∑ f, 2 * #(good f) < ∑ _ : Y → Z, Fintype.card Ω :=
      sum_lt_sum_of_nonempty univ_nonempty (fun i _ => hx i)
    rw [← mul_sum,hv,mul_sum] at h
    apply (not_le.mpr h)
    calc
      _ = ∑ _x : Ω, Fintype.card (Y → Z) := by simp [mul_comm]
      _ ≤ _ := by
        apply sum_le_sum
        intro x _
        have := hl x
        rw [card_sdiff_of_subset (subset_univ _),card_univ]
        omega
  obtain ⟨f,hf⟩ := hg
  refine ⟨f,good f,hf,?_⟩
  intro x hx b h
  by_contra hn
  exact (mem_filter.mp hx).2 (mem_biUnion.mpr
    ⟨b,mem_univ _,mem_filter.mpr ⟨mem_univ _,hn,h⟩⟩)

end
end RateCut
