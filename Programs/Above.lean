import Programs.Listed

/-! From threshold three to a fixed target with every missing direction made reciprocal. -/

namespace RateCut.Cert.Above
open Fraction
open scoped Classical
noncomputable section
variable {u v : ℕ}

def program (hc : u.Coprime (v+1)) (p : MatrixCode) : MatrixCode :=
  if h : Goal.rem u v = 0 then Padding.pad (Goal.part u v-3) p
  else
    Padding.pad (Goal.part u v-2) (Padding.close
      (CapCode.program v (penny (Nat.pos_of_ne_zero h) (Goal.small u v) (Goal.reduced hc)).toTest
        (Padding.pad (Goal.rem u v-1) p)))

theorem primitive (hc : u.Coprime (v+1)) : Primrec (program hc) := by
  by_cases h : Goal.rem u v = 0
  · apply (Padding.primitive_pad.comp (Primrec.const (Goal.part u v-3)) Primrec.id).of_eq
    intro p
    simp [program,h]
  let P := (penny (Nat.pos_of_ne_zero h) (Goal.small u v) (Goal.reduced hc)).toTest
  apply (Padding.primitive_pad.comp (Primrec.const (Goal.part u v-2))
    (Padding.close_primitive.comp ((CapCode.primitive v P).comp
      (Padding.primitive_pad.comp (Primrec.const (Goal.rem u v-1)) Primrec.id)))).of_eq
  intro p
  simp [program,h,P]

theorem closed {G : Graph} {p : MatrixCode} (h : Padding.numbered G p) :
    Padding.numbered G.reciprocal (Padding.close p) := by
  obtain ⟨n,e,rfl⟩ := h
  exact ⟨n,e,Padding.reciprocal e⟩

theorem correct {G : Graph} {p : MatrixCode} (h : Padding.numbered G p)
    (hc : u.Coprime (v+1)) : Padding.numbered (G.aboveTwo u v hc) (program hc p) := by
  unfold Graph.aboveTwo program
  split
  · exact Padding.correct _ _ h _
  rename_i hz
  let P := (penny (Nat.pos_of_ne_zero hz) (Goal.small u v) (Goal.reduced hc)).toTest
  exact Padding.correct _ _ (closed (CapCode.correct v P
    (Padding.correct _ _ h (Goal.rem u v-1)))) _

/-- The directed output omits only the reciprocal closure. -/
def direct (hc : u.Coprime (v+1)) (p : MatrixCode) : MatrixCode :=
  if h : Goal.rem u v = 0 then Padding.pad (Goal.part u v-3) p
  else
    Padding.pad (Goal.part u v-2)
      (CapCode.program v (penny (Nat.pos_of_ne_zero h) (Goal.small u v) (Goal.reduced hc)).toTest
        (Padding.pad (Goal.rem u v-1) p))

theorem direct_primitive (hc : u.Coprime (v+1)) : Primrec (direct hc) := by
  by_cases h : Goal.rem u v = 0
  · apply (Padding.primitive_pad.comp (Primrec.const (Goal.part u v-3)) Primrec.id).of_eq
    intro p
    simp [direct,h]
  let P := (penny (Nat.pos_of_ne_zero h) (Goal.small u v) (Goal.reduced hc)).toTest
  apply (Padding.primitive_pad.comp (Primrec.const (Goal.part u v-2))
    ((CapCode.primitive v P).comp
      (Padding.primitive_pad.comp (Primrec.const (Goal.rem u v-1)) Primrec.id))).of_eq
  intro p
  simp [direct,h,P]

theorem direct_correct {G : Graph} {p : MatrixCode} (h : Padding.numbered G p)
    (hc : u.Coprime (v+1)) : Padding.numbered (G.directAbove u v hc) (direct hc p) := by
  unfold Graph.directAbove direct
  split
  · exact Padding.correct _ _ h _
  rename_i hz
  let P := (penny (Nat.pos_of_ne_zero hz) (Goal.small u v) (Goal.reduced hc)).toTest
  exact Padding.correct _ _ (CapCode.correct v P
    (Padding.correct _ _ h (Goal.rem u v-1))) _

end
end RateCut.Cert.Above
