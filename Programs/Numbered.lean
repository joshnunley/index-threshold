import Programs.Resolve

namespace RateCut.Cert.CapCode
open Source DiagramCode
open scoped Classical
noncomputable section

theorem reduced (q : ℚ) (h : 2 < q) : ∃ u v : ℕ, 2 * (v+1) < u ∧
    u.Coprime (v+1) ∧ Goal.value u v = (q:ℝ) ∧ Goal.part u v = ⌊q⌋₊ := by
  have hu : (q.num.natAbs : ℤ) = q.num := Int.natAbs_of_nonneg
    (Rat.num_pos.mpr (by linarith : 0 < q)).le
  have hq : (q.num.natAbs:ℚ) / q.den = q := by
    rw [← Int.cast_natCast,hu,Rat.num_div_den]
  refine ⟨q.num.natAbs,q.den-1,?_⟩
  unfold Goal.value Goal.part
  rw [Nat.sub_add_cancel q.den_pos]
  refine ⟨?_,q.reduced,?_,?_⟩
  · rw [←hq] at h
    have t := (lt_div_iff₀ (by exact_mod_cast q.den_pos : (0:ℚ) < q.den)).mp h
    exact_mod_cast t
  · rw [Rat.cast_def,← Int.cast_natCast,hu]
  rw [← Nat.floor_div_eq_div (K:=ℚ),hq]

/-- The test is asked to work on any numbering of the input graph. -/
theorem no_matrix_test {Γ : Type} [Group Γ] [IsMulTorsionFree Γ] {A : ℕ → Instance Γ}
    (hard : Hard A) (ha : Input A) (exactly : Bool) {q : ℚ} (hq : 2 < q)
    {ε : ℝ} (hε : 0 < ε)
    {B : Graph → ℝ → Prop} (hb : Objective B) {p : ℕ → Prop} (hp : REPred p) :
    ¬ (∀ (G : Graph) (n : ℕ) (e : G.D ≃ Fin n), G.Promised ⌊q⌋₊ (q:ℝ) ε →
      (p (Encodable.encode (matrix G e)) ↔ Answer B exactly (q:ℝ) G)) := by
  obtain ⟨u,v,h,hc,hv,hp'⟩ := reduced q hq
  intro test
  apply no_rational_test hard ha exactly h hc hε hb hp
  intro G
  rw [hp',hv]
  exact test G _ (Padding.order G)
end
end RateCut.Cert.CapCode
