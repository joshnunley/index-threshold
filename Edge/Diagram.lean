import Edge.Six

/-! Port and square incidence data for the groupcast in AN §5.7. A port
    has a preferred orientation. A square may traverse it either way. -/
namespace RateCut.Source
open Equiv
open scoped Classical
noncomputable section

abbrev Node := Fin 4

inductive Mark (L P : Type)
  | datum (i : Node) (h : L)
  | mask (s : P)
  | out (i : Node)
  | sum
  | weighted
  deriving Fintype

def Joins (a b i j : Node) := (a = i ∧ b = j) ∨ (a = j ∧ b = i)

structure Diagram (L P Q : Type) where
  e : L
  a : P → Node
  b : P → Node
  lab : P → L
  sides : ∀ s, a s ≠ b s
  unitPort : P
  marked : P
  distinct : unitPort ≠ marked
  unitEdge : a unitPort = 0 ∧ b unitPort = 2 ∧ lab unitPort = e
  markEdge : a marked = 0 ∧ b marked = 2
  node : Q → Node ≃ Node
  x : Q → P
  y : Q → P
  u : Q → P
  v : Q → P
  xedge : ∀ q, Joins (a (x q)) (b (x q)) (node q 0) (node q 1)
  yedge : ∀ q, Joins (a (y q)) (b (y q)) (node q 1) (node q 2)
  uedge : ∀ q, Joins (a (u q)) (b (u q)) (node q 0) (node q 3)
  vedge : ∀ q, Joins (a (v q)) (b (v q)) (node q 3) (node q 2)

namespace Diagram
open Mark
variable {L P Q : Type} (D : Diagram L P Q)

def touches (i : Node) (s : P) := D.a s = i ∨ D.b s = i

def localRow (i : Node) : Set (Mark L P)
  | datum j _ => i = j
  | mask s => D.touches i s
  | out j => i = j
  | _ => False

def globalRow (L P : Type) (z : Bool) : Set (Mark L P)
  | datum _ _ => True
  | sum => z = false
  | weighted => z = true
  | _ => False

def fromSum (L P : Type) (i : Node) : Set (Mark L P)
  | datum j _ => j ≠ i
  | mask _ | sum => True
  | _ => False

def fromPort (s : P) : Set (Mark L P)
  | datum i h => (i = D.a s → h ≠ D.e) ∧ (i = D.b s → h ≠ D.lab s)
  | mask t => t ≠ s
  | weighted => True
  | out i => i = D.b s
  | _ => False

def fromSquare (q : Q) : Set (Mark L P)
  | datum _ _ => True
  | mask s => s ≠ D.x q ∧ s ≠ D.y q ∧ s ≠ D.u q ∧ s ≠ D.v q
  | out i => i ≠ 0
  | _ => False

def fromPair : Set (Mark L P)
  | datum _ _ => True
  | mask s => s ≠ D.unitPort ∧ s ≠ D.marked
  | out i => i = 0 ∨ i = 2
  | _ => False

inductive Want : Mark L P → Set (Mark L P) → Prop
  | row (i t) (h : t ∈ D.localRow i) : Want t (D.localRow i \ {t})
  | check (z t) (h : t ∈ globalRow L P z) : Want t (globalRow L P z \ {t})
  | spread (i) : Want (out i) (fromSum L P i)
  | port (s) : Want (out (D.a s)) (D.fromPort s)
  | square (q) : Want (out 0) (D.fromSquare q)
  | pair : Want (mask D.marked) D.fromPair

def game : Game (Mark L P) := fun i J =>
  ∃ S, D.Want i S ∧ i ∉ S ∧ J = (insert i S)ᶜ

theorem proper : Proper D.game := by
  intro i
  have h : ∃ S, D.Want i S ∧ i ∉ S := by
    cases i with
    | datum j k => exact ⟨_,.row j _ rfl,by simp⟩
    | mask s => exact ⟨_,.row (D.a s) _ (Or.inl rfl),by simp⟩
    | out j => exact ⟨_,.row j _ rfl,by simp⟩
    | sum => exact ⟨_,.check false _ rfl,by simp⟩
    | weighted => exact ⟨_,.check true _ rfl,by simp⟩
  obtain ⟨S,hs,hi⟩ := h
  exact ⟨_,by simp, S,hs,hi,rfl⟩

def board [Fintype L] [Fintype P] : Board :=
  ⟨Mark L P,D.game,D.proper⟩

end Diagram
end
end RateCut.Source
