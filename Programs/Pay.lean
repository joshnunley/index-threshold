import Programs.Sweep

/-! The exact directed output for any fixed reduced rational. All branching
    on the target parameters is outside the computation on diagram codes. -/
namespace RateCut.Cert.CapCode
open Fraction DiagramCode Source
open scoped Classical
noncomputable section
variable {u v : ℕ}

def build (w : ℕ) (hc : u.Coprime (v+1)) (c : Data) : MatrixCode :=
  if h : Goal.rem u v = 0 then
    Fold.make v w (Goal.part u v-3) (original c)
  else
    Padding.pad (Goal.part u v-2)
      (program v (penny (Nat.pos_of_ne_zero h) (Goal.small u v) (Goal.reduced hc)).toTest
        (Fold.make v w (Goal.rem u v-1) (original c)))

theorem build_primitive (w : ℕ) (hc : u.Coprime (v+1)) : Primrec (build w hc) := by
  by_cases h : Goal.rem u v = 0
  · apply ((Fold.make_primitive v w (Goal.part u v-3)).comp original_primitive).of_eq
    intro c
    simp [build,h]
  let P := (penny (Nat.pos_of_ne_zero h) (Goal.small u v) (Goal.reduced hc)).toTest
  apply (Padding.primitive_pad.comp (Primrec.const (Goal.part u v-2))
    ((primitive v P).comp ((Fold.make_primitive v w (Goal.rem u v-1)).comp original_primitive))).of_eq
  intro c
  simp [build,h,P]

variable {Γ : Type} [Group Γ] {A : ℕ → Instance Γ}

theorem build_ok {a : Instance Γ} {c : Data} (h : DiagramCode.Presents c a.D)
    (w : ℕ) (hc : u.Coprime (v+1)) :
    Padding.numbered (Source.output false w hc a) (build w hc c) := by
  have ha : Padding.numbered a.graph (original c) := original_ok h
  simp only [build,Source.output,Bool.false_eq_true,ite_false,Board.directedAt,Graph.directAbove]
  split
  · exact Fold.make_ok ha v w _
  rename_i hz
  let P := (penny (Nat.pos_of_ne_zero hz) (Goal.small u v) (Goal.reduced hc)).toTest
  exact Padding.correct _ _ (correct v P (Fold.make_ok ha v w (Goal.rem u v-1))) (Goal.part u v-2)

theorem codes (ha : Input A) (w : ℕ) (hc : u.Coprime (v+1)) :
    Computable (fun i => Cert.encode Padding.order (Source.output false w hc (A i))) := by
  obtain ⟨c,hc',h⟩ := ha
  exact Padding.computable_codes ((build_primitive w hc).to_comp.comp hc')
    (fun i => build_ok (h i) w hc)

end
end RateCut.Cert.CapCode
