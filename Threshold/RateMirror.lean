import Threshold.RateBoard

/-! A symmetric missing-side-information graph built from eleven private vertices per request. -/

namespace RateCut
open Finset Function
open scoped Classical
noncomputable section

namespace Mirror
variable {G : Graph} {I : Type} {r : ℝ}

inductive Label
  | u | v | c
  | x (b : Bool)
  | o (b : Bool)
  | y (b : Bool)
  | z (b : Bool)
  deriving Fintype, DecidableEq

open Label

abbrev Place (I : Type) := I ⊕ I × Label
def old (i : I) : Place I := Sum.inl i
def pt (i : I) (l : Label) : Place I := Sum.inr (i,l)

def adj : Label → Set Label
  | u => {c,o false,o true}
  | v => {c,x false,x true}
  | c => {u,v,y false,y true}
  | x b => {o b,z b,v}
  | o b => {x b,z b,u}
  | y b => {c,y (!b),z b}
  | z b => {x b,o b,y b}

lemma swap {l m} (h : m ∈ adj l) : l ∈ adj m := by
  cases l <;> simp only [adj,Set.mem_insert_iff,Set.mem_singleton_iff] at h <;>
    (repeat' cases_type Or) <;> subst_vars <;> simp [adj]

lemma irref (l) : l ∉ adj l := by cases l <;> simp [adj]

def hidden (G : Graph) (i : G.D) : Label → Set G.D
  | u => G.miss i
  | c | v => {i}
  | _ => ∅

def miss (G : Graph) : Place G.D → Set (Place G.D)
  | .inl k => {p | ∃ i l, p = pt i l ∧ k ∈ hidden G i l}
  | .inr (i,l) => pt i '' adj l ∪ old '' hidden G i l

lemma basic {i j : G.D} : old i ∉ miss G (old j) := by
  simp [miss,old,pt]

lemma across {i j : G.D} {l : Label} :
    old j ∈ miss G (pt i l) ↔ j ∈ hidden G i l := by simp [miss,old,pt]

lemma same {i j : G.D} {l m : Label} :
    pt j m ∈ miss G (pt i l) ↔ i = j ∧ m ∈ adj l := by simp [miss,old,pt,and_comm]

def graph (G : Graph) : Graph where
  D := Place G.D
  miss := miss G
  loop := by
    rintro (i|⟨i,l⟩)
    · exact basic
    exact fun h => irref l (same.mp h).2

theorem symmetric (G : Graph) : ∀ p q, p ∈ (graph G).miss q → q ∈ (graph G).miss p := by
  rintro (j|⟨j,m⟩) (i|⟨i,l⟩) h
  · exact False.elim (basic (G:=G) (i:=j) (j:=i) h)
  · exact ⟨i,l,rfl,across.mp h⟩
  · obtain ⟨i',l',he,hz⟩ := h
    rw [he]
    exact across.mpr hz
  exact same.mpr ⟨(same.mp h).1.symm,swap (same.mp h).2⟩

end Mirror

end
end RateCut
