import Programs.Names

namespace RateCut.Cert.DiagramCode
open Source Mark
open scoped Classical
noncomputable section

def atNode (c : Data) (i : ℕ) (t : Tag) :=
  t.1 = i+4 ∨ (t.1 = 0 ∧ ∃ r ∈ c.2.2.1, r.1 = t.2 ∧ (r.2.1 = i ∨ r.2.2.1 = i)) ∨
    (t.1 = 1 ∧ t.2 = i)
def allData (z : Bool) (t : Tag) :=
  4 ≤ t.1 ∨ (t.1 = 2 ∧ z = false) ∨ (t.1 = 3 ∧ z = true)
def spread (i : ℕ) (t : Tag) :=
  (4 ≤ t.1 ∧ ¬ t.1 = i+4) ∨ t.1 = 0 ∨ t.1 = 2
def byPort (c : Data) (r : Four) (t : Tag) :=
  (4 ≤ t.1 ∧ (t.1 = r.2.1+4 → ¬ t.2 = c.2.1.1) ∧ (t.1 = r.2.2.1+4 → ¬ t.2 = r.2.2.2)) ∨
  (t.1 = 0 ∧ ¬ t.2 = r.1) ∨ t.1 = 3 ∨ (t.1 = 1 ∧ t.2 = r.2.2.1)
def bySquare (r : Four) (t : Tag) :=
  4 ≤ t.1 ∨
    (t.1 = 0 ∧ ¬ t.2 = r.1 ∧ ¬ t.2 = r.2.1 ∧ ¬ t.2 = r.2.2.1 ∧ ¬ t.2 = r.2.2.2) ∨
    (t.1 = 1 ∧ ¬ t.2 = 0)
def byPair (c : Data) (t : Tag) :=
  4 ≤ t.1 ∨ (t.1 = 0 ∧ ¬ t.2 = c.2.1.2.1 ∧ ¬ t.2 = c.2.1.2.2) ∨
    (t.1 = 1 ∧ (t.2 = 0 ∨ t.2 = 2))

variable {L P Q : Type} {c : Data} {D : Diagram L P Q}
  {e : L ≃ Fin c.1.1} {p : P ≃ Fin c.1.2} (h : Describes c D e p)

include h
lemma atNode_ok (i : Node) (x : Mark L P) :
    atNode c i.val (label e p x) ↔ x ∈ D.localRow i := by
  have touch (s : P) : (∃ r ∈ c.2.2.1, r.1 = (p s).val ∧
      (r.2.1 = i.val ∨ r.2.2.1 = i.val)) ↔ D.touches i s := by
    simp only [h.ports]
    constructor
    · rintro ⟨r,⟨t,rfl⟩,ht,H⟩
      have he : t = s := p.injective (Fin.ext ht)
      subst t
      simpa [port,Fin.val_inj,Diagram.touches] using H
    intro H
    exact ⟨_,⟨s,rfl⟩,rfl,by simpa [port,Fin.val_inj,Diagram.touches] using H⟩
  change _ ↔ D.localRow i x
  cases x <;> simp [atNode,label,Diagram.localRow,Fin.val_inj,touch,-Prod.exists]
  all_goals exact eq_comm

omit h in
lemma allData_ok (z : Bool) (x : Mark L P) :
    allData z (label e p x) ↔ x ∈ Diagram.globalRow L P z := by
  change _ ↔ Diagram.globalRow L P z x
  cases x <;> simp [allData,label,Diagram.globalRow]

omit h in
lemma spread_ok (i : Node) (x : Mark L P) :
    spread i.val (label e p x) ↔ x ∈ Diagram.fromSum L P i := by
  change _ ↔ Diagram.fromSum L P i x
  cases x <;> simp [spread,label,Diagram.fromSum,Fin.val_inj]

lemma byPort_ok (s : P) (x : Mark L P) :
    byPort c (port D e p s) (label e p x) ↔ x ∈ D.fromPort s := by
  change _ ↔ D.fromPort s x
  cases x <;> simp [byPort,port,label,Diagram.fromPort,h.unit,Fin.val_inj]

omit h in
lemma bySquare_ok (q : Q) (x : Mark L P) :
    bySquare (square D p q) (label e p x) ↔ x ∈ D.fromSquare q := by
  change _ ↔ D.fromSquare q x
  cases x <;> simp [bySquare,square,label,Diagram.fromSquare,Fin.val_inj]

lemma byPair_ok (x : Mark L P) :
    byPair c (label e p x) ↔ x ∈ D.fromPair := by
  change _ ↔ D.fromPair x
  cases x <;> simp [byPair,label,Diagram.fromPair,h.mark,h.base,Fin.val_inj]
  rename_i i
  fin_cases i <;> decide
end
end RateCut.Cert.DiagramCode
