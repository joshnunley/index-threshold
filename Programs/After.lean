import Programs.Integrated

namespace RateCut.Cert.DiagramCode
open Source
open scoped Classical
noncomputable section

/-- Each finite diagram has a code. This pointwise fact does not imply
    computability of a sequence of such codes. -/
theorem can_present {L P Q : Type} [Fintype L] [Fintype P] [Fintype Q]
    (D : Diagram L P Q) : ∃ c, Presents c D := by
  let e := Fintype.equivFin L
  let p := Fintype.equivFin P
  let ports := (Finset.univ : Finset P).toList.map (port D e p)
  let squares := (Finset.univ : Finset Q).toList.map (square D p)
  let c : Data := ((Fintype.card L,Fintype.card P),
    ((e D.e).val,(p D.unitPort).val,(p D.marked).val),ports,squares)
  refine ⟨c,e,p,rfl,rfl,rfl,?_,?_⟩
  · intro z
    change z ∈ ports ↔ _
    simp [ports]
  intro z
  change z ∈ squares ↔ _
  simp [squares]

/-- No c.e. answer on all promised graphs, already from the directed
    integral branch. The same numbering works for all objectives. -/
theorem no_integer_test {Γ : Type} [Group Γ] [IsMulTorsionFree Γ] {A : ℕ → Instance Γ}
    (hard : Hard A) (ha : Input A) (exactly : Bool) {u : ℕ} (h : 2 < u)
    {ε : ℝ} (hε : 0 < ε) {B : Graph → ℝ → Prop} (hb : Objective B)
    {p : ℕ → Prop} (hp : REPred p) :
    ¬ (∀ G : Graph, G.Promised u (u:ℝ) ε →
      (p (Cert.encode Padding.order G) ↔ Answer B exactly (u:ℝ) G)) := by
  obtain ⟨w,hw⟩ := exists_nat_gt (1/ε)
  have he : 1/((w+1:ℕ):ℝ) ≤ ε := by
    push_cast
    apply (div_le_iff₀ (by positivity : 0 < (w:ℝ)+1)).mpr
    have ht := (div_lt_iff₀ hε).mp hw
    nlinarith
  intro test
  exact directed_test hard ha exactly w h (Nat.coprime_one_right _) he hb hp
    (fun _ => test _)
end
end RateCut.Cert.DiagramCode
