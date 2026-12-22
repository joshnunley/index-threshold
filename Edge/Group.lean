import Edge.Sofic

/-! From an honest label assignment to an all-fields source at six.
    Only the distinguished group element needs infinite order. -/
namespace RateCut.Source.Diagram
open Equiv
open scoped Classical
noncomputable section

variable {Γ L P Q : Type} [Group Γ] {D : Diagram L P Q} {l : L → Γ}
    [Fintype L] [Fintype P] [Fintype Q]

omit [Fintype P] [Fintype Q] in
theorem approximable (sofic : Sofic Γ) (a : D.Realizes l)
    (long : ∀ j : ℕ, l (D.lab D.marked) ^ (j+1) ≠ 1) :
    D.Approximable := by
  intro d ζ hζ
  let η := ζ/((d:ℝ)+6)
  obtain ⟨n,hn,f,hf⟩ := sofic (D.table l d) η (by unfold η; positivity)
  have h0 : 0 ≤ η*n := by unfold η; positivity
  have budget : ((d:ℝ)+6)*(η*n) = ζ*n := by
    rw [← mul_assoc,show ((d:ℝ)+6)*η = ζ from mul_div_cancel₀ _ (by positivity)]
  refine ⟨n,hn,f ∘ l,by rw [Function.comp_apply,a.unit,hf.unit],?_,?_⟩
  · intro j hj
    have i := power_close hf _ hj
    have e := i.free (hf.free _ (power_in hj) (long j))
    apply e.trans
    rw [← budget]
    push_cast
    have hj' : (j:ℝ) < d := by exact_mod_cast hj
    nlinarith
  intro q
  apply (square_close hf a h0 q).weaken
  rw [← budget]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (Nat.cast_nonneg _)) h0

omit [Fintype Q] in
lemma lower {r : ℝ} (p : (D.board.unicast 5).atMost r) : 6 ≤ r := by
  have b := D.board.unicast_low 5 ⟨Mark.sum⟩ p
  norm_num at b
  exact b

theorem source (sofic : Sofic Γ) (a : D.Realizes l)
    (long : ∀ j : ℕ, l (D.lab D.marked) ^ (j+1) ≠ 1) :
    (D.board.unicast 5).AllLinear 6 ∧ (D.board.unicast 5).atMost 6 ∧
    ∀ r, (D.board.unicast 5).atMost r → 6 ≤ r := by
  have h := unicast (approximable sofic a long)
  exact ⟨h,Fields.lower (h ℚ),fun _ => lower⟩

end
end RateCut.Source.Diagram
