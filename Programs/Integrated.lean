import Programs.Drive
import Programs.Proof

/-! The directed integral branch of the operational reduction.
    Input data are the finite lists of labels, ports and ordered square sides.
    No group multiplication, code enumeration or output oracle is required. -/
namespace RateCut.Cert.DiagramCode
open Source
open scoped Classical
noncomputable section

variable {Γ : Type} [Group Γ] {u w : ℕ} {ε : ℝ} {A : ℕ → Instance Γ}

def operational (u w : ℕ) (c : Data) :=
  Fold.make 0 w (u-3) (original c)

theorem operational_primitive (u w : ℕ) : Primrec (operational u w) :=
  (Fold.make_primitive 0 w (u-3)).comp original_primitive

theorem operational_ok {a : Instance Γ} {c : Data} (h : Presents c a.D)
    (w : ℕ) (hc : u.Coprime (0+1)) :
    Padding.numbered (Source.output (v:=0) false w hc a) (operational u w c) := by
  have ha : Padding.numbered a.graph (original c) := original_ok h
  have hu : Goal.rem u 0 = 0 := by unfold Goal.rem; omega
  have hi : Goal.part u 0 = u := by simp [Goal.part]
  simp only [Source.output,Bool.false_eq_true,ite_false,Board.directedAt,Graph.directAbove,hu,hi,
    dite_true]
  exact Fold.make_ok ha 0 w (u-3)

/-- The computable presentation only describes the input incidence data.
    In particular the labeling by group elements is absent. -/
def Input (A : ℕ → Instance Γ) : Prop :=
  ∃ c : ℕ → Data, Computable c ∧ ∀ i, Presents (c i) (A i).D

theorem codes (ha : Input A) (w : ℕ) (hc : u.Coprime (0+1)) :
    Computable (fun i => Cert.encode Padding.order (Source.output (v:=0) false w hc (A i))) := by
  obtain ⟨c,hc',h⟩ := ha
  exact Padding.computable_codes ((operational_primitive u w).to_comp.comp hc')
    (fun i => operational_ok (h i) w hc)

variable [IsMulTorsionFree Γ]

theorem directed_cutoff (hard : Hard A) (ha : Input A) (w : ℕ)
    (h : 2 < u) (hc : u.Coprime (0+1)) (he : 1/((w+1:ℕ):ℝ) ≤ ε)
    {p : ℕ → Prop} (hp : REPred p) :
    ¬ OnOutputs (Source.output (v:=0) false w hc ∘ A) (Cert.encode Padding.order) u (u:ℝ) ε p := by
  simpa [Goal.part,Goal.value] using
    matrix_cutoff (v:=0) hard false w h hc he Padding.order (codes ha w hc) hp

theorem directed_test (hard : Hard A) (ha : Input A) (exactly : Bool) (w : ℕ)
    (h : 2 < u) (hc : u.Coprime (0+1)) (he : 1/((w+1:ℕ):ℝ) ≤ ε)
    {B : Graph → ℝ → Prop} (hb : Objective B) {p : ℕ → Prop} (hp : REPred p) :
    let X := Source.output (v:=0) false w hc ∘ A
    ¬ (∀ i, (X i).Promised u (u:ℝ) ε →
      (p (Cert.encode Padding.order (X i)) ↔ Answer B exactly (u:ℝ) (X i))) := by
  simpa [Goal.part,Goal.value] using
    matrix_test (v:=0) hard false exactly w h hc he Padding.order (codes ha w hc) hb hp

end
end RateCut.Cert.DiagramCode
