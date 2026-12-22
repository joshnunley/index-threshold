import Mathlib

/-! A rational functional respecting any finite table of comparisons.
    Only strict slack inequalities need open neighborhoods. -/
namespace RateCut.Cert
open Module
open scoped Classical
noncomputable section

variable {ι : Type} (b : Basis ι ℚ ℝ)

lemma evaluate (x : ℝ) :
    Continuous (fun f : ι → ℝ => b.constr ℚ f x) := by
  simp only [Basis.constr_apply,Finsupp.sum,Rat.smul_def]
  fun_prop

lemma at_basis (x : ℝ) : b.constr ℚ b x = x := by
  rw [Basis.constr_apply]
  exact b.linearCombination_repr x

lemma as_real (f : ι → ℚ) (x : ℝ) :
    ((b.constr ℚ f x : ℚ) : ℝ) = b.constr ℚ (fun i => (f i:ℝ)) x := by
  simp [Basis.constr_apply,Finsupp.sum,Rat.smul_def]

lemma positive (S : Finset ℝ) (hs : ∀ x ∈ S, 0 < x) :
    ∃ T : ℝ →ₗ[ℚ] ℚ, ∀ x ∈ S, 0 < T x := by
  let I := ↥(Basis.ofVectorSpaceIndex ℚ ℝ)
  let a : Basis I ℚ ℝ := Basis.ofVectorSpace ℚ ℝ
  let U (x) := {f : I → ℝ | 0 < a.constr ℚ f x}
  have ho : IsOpen (⋂ x ∈ S, U x) := by
    apply isOpen_biInter_finset
    intro x _
    exact isOpen_lt continuous_const (evaluate a x)
  have hn : (⋂ x ∈ S, U x).Nonempty := by
    refine ⟨a,Set.mem_iInter₂.mpr ?_⟩
    intro x hx
    change 0 < a.constr ℚ a x
    rw [at_basis]
    exact hs x hx
  have hd : DenseRange (fun f : I → ℚ => fun i => (f i:ℝ)) :=
    DenseRange.piMap (f:=fun _ : I => (Rat.cast : ℚ → ℝ)) (fun _ => Rat.denseRange_cast)
  obtain ⟨f,hf⟩ := hd.exists_mem_open ho hn
  refine ⟨a.constr ℚ f,fun x hx => ?_⟩
  apply Rat.cast_pos (K:=ℝ) |>.mp
  rw [as_real]
  exact Set.mem_iInter₂.mp hf x hx

/-- A functional preserving comparisons on a finite set and fixing rationals. -/
theorem retraction (S : Finset ℝ) :
    ∃ T : ℝ →ₗ[ℚ] ℚ, (∀ q : ℚ, T q = q) ∧
      ∀ x ∈ S, ∀ y ∈ S, x ≤ y → T x ≤ T y := by
  let deltas := ((S ×ˢ S).image (fun p => p.2-p.1)).filter (0 < ·)
  obtain ⟨f,hf⟩ := positive (insert 1 deltas) (by simp [deltas])
  have h : 0 < f 1 := hf _ (Finset.mem_insert_self ..)
  let T := (f 1)⁻¹ • f
  refine ⟨T,?_,?_⟩
  · intro q
    change (f 1)⁻¹ * f (q:ℝ) = q
    rw [show (q:ℝ) = q • (1:ℝ) by simp, map_smul,smul_eq_mul,mul_comm q,← mul_assoc,
      inv_mul_cancel₀ h.ne',one_mul]
  intro x hx y hy hxy
  rcases hxy.eq_or_lt with e|e
  · rw [e]
  have p : 0 < f (y-x) := hf _ (Finset.mem_insert_of_mem (Finset.mem_filter.mpr
    ⟨Finset.mem_image.mpr ⟨(x,y), Finset.mem_product.mpr ⟨hx,hy⟩,rfl⟩,sub_pos.mpr e⟩))
  rw [map_sub,sub_pos] at p
  exact mul_le_mul_of_nonneg_left p.le (inv_nonneg.mpr h.le)

end
end RateCut.Cert
