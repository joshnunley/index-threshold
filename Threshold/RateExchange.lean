import Threshold.RateArms

/-! Walking two coordinate lists apart by equal exchanges. -/

namespace RateCut
open Finset Function
open scoped Classical
noncomputable section

namespace Fraction
variable {a b c d x y z n : ℕ} {V W : Type} {r : ℝ}

variable [Finite W]

lemma exchange {L R : Set W} (hW : 2*b ≤ Nat.card W)
    (hl : L.ncard = b) (hr : R.ncard = b)
    (hz : z ≤ (L ∩ R).ncard) :
    ∃ M : Set W, M.ncard = b ∧ (M ∩ R).ncard = (L ∩ R).ncard-z ∧
        (L ∪ M).ncard ≤ b+z := by
  obtain ⟨X,hx,hxc⟩ := Set.exists_subset_card_eq hz
  have hu := Set.ncard_union_add_ncard_inter L R
  obtain ⟨Y,hy,hyc⟩ := Set.exists_subset_card_eq
    (show z ≤ (L ∪ R)ᶜ.ncard by rw [Set.ncard_compl]; omega)
  have h1 : X ⊆ L := hx.trans Set.inter_subset_left
  have h2 : Disjoint (L \ X) Y := Set.disjoint_right.mpr (fun _ h hh => hy h (.inl hh.1))
  refine ⟨(L \ X) ∪ Y,?_,?_,?_⟩
  · rw [Set.ncard_union_eq h2,Set.ncard_sdiff h1]
    have := Set.ncard_le_ncard h1
    omega
  · rw [show ((L \ X) ∪ Y) ∩ R = (L ∩ R) \ X by grind,Set.ncard_sdiff hx,hxc]
  rw [show L ∪ ((L \ X) ∪ Y) = L ∪ Y by grind]
  exact (Set.ncard_union_le ..).trans (by omega)

lemma path {L R : Set W} (hW : 2*b ≤ Nat.card W)
    (hl : L.ncard = b) (hr : R.ncard = b) (hz : (L ∩ R).ncard = n*z) :
    ∃ v : Fin (n+1) → Set W, v 0 = L ∧ Disjoint (v (Fin.last n)) R ∧
       (∀ i, (v i).ncard = b) ∧
       ∀ i : Fin n, (v i.castSucc ∪ v i.succ).ncard ≤ b+z := by
  induction n generalizing L with
  | zero =>
    refine ⟨fun _ => L,rfl,?_,fun _ => hl,fun i => Fin.elim0 i⟩
    rw [Set.disjoint_iff_inter_eq_empty,← Set.ncard_eq_zero]
    simpa using hz
  | succ n ih =>
    rw [Nat.succ_mul] at hz
    obtain ⟨M,hm,hi,hu⟩ := exchange hW hl hr (show z ≤ (L ∩ R).ncard by omega)
    obtain ⟨v,h0,h1,h2,h3⟩ := ih hm (by omega)
    refine ⟨Fin.cons L v,by simp,?_,?_,?_⟩
    · rw [show Fin.last (n+1) = (Fin.last n).succ by rfl,Fin.cons_succ]; exact h1
    · intro i
      cases i using Fin.cases with
      | zero => simpa using hl
      | succ j => simpa using h2 j
    intro i
    cases i using Fin.cases with
    | zero => simpa [h0] using hu
    | succ j => simpa using h3 j

end Fraction

end
end RateCut
