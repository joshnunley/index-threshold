import Programs.Pay

namespace RateCut.Cert.CapCode
open DiagramCode Source
open scoped Classical
noncomputable section
variable {Γ : Type} [Group Γ] [IsMulTorsionFree Γ] {A : ℕ → Instance Γ}
  {u v : ℕ} {ε : ℝ}

theorem directed_cutoff (hard : Hard A) (ha : Input A) (w : ℕ)
    (h : 2*(v+1) < u) (hc : u.Coprime (v+1)) (he : 1/((w+1:ℕ):ℝ) ≤ ε)
    {p : ℕ → Prop} (hp : REPred p) :
    ¬ OnOutputs (Source.output false w hc ∘ A) (Cert.encode Padding.order)
      (Goal.part u v) (Goal.value u v) ε p :=
  matrix_cutoff hard false w h hc he Padding.order (codes ha w hc) hp

theorem directed_test (hard : Hard A) (ha : Input A) (exactly : Bool) (w : ℕ)
    (h : 2*(v+1) < u) (hc : u.Coprime (v+1)) (he : 1/((w+1:ℕ):ℝ) ≤ ε)
    {B : Graph → ℝ → Prop} (hb : Objective B) {p : ℕ → Prop} (hp : REPred p) :
    let X := Source.output false w hc ∘ A
    let q := Goal.value u v
    ¬ (∀ i, (X i).Promised (Goal.part u v) q ε →
      (p (Cert.encode Padding.order (X i)) ↔ Answer B exactly q (X i))) :=
  matrix_test hard false exactly w h hc he Padding.order (codes ha w hc) hb hp

/-- The input consists only of computable source incidence lists and the hard family.
    Fixed target u/(v+1), with no oracle for the output graphs or feasibility. -/
theorem no_rational_test (hard : Hard A) (ha : Input A) (exactly : Bool)
    (h : 2*(v+1) < u) (hc : u.Coprime (v+1)) (hε : 0 < ε)
    {B : Graph → ℝ → Prop} (hb : Objective B) {p : ℕ → Prop} (hp : REPred p) :
    let q := Goal.value u v
    ¬ (∀ G : Graph, G.Promised (Goal.part u v) q ε →
      (p (Cert.encode Padding.order G) ↔ Answer B exactly q G)) := by
  obtain ⟨w,hw⟩ := exists_nat_gt (1/ε)
  have he : 1/((w+1:ℕ):ℝ) ≤ ε := by
    push_cast
    apply (div_le_iff₀ (by positivity : 0 < (w:ℝ)+1)).mpr
    have ht := (div_lt_iff₀ hε).mp hw
    nlinarith
  intro q test
  exact directed_test hard ha exactly w h hc he hb hp (fun _ => test _)

end
end RateCut.Cert.CapCode
