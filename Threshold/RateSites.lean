import Threshold.RatePattern

/-! Two walks through a pair of anchors at each position of the original graph. -/

namespace RateCut
open Finset Function
open scoped Classical
noncomputable section

namespace Fraction
variable {a b c d x y z n : ℕ} {V W : Type} {r : ℝ}

inductive Site (I : Type) (n : ℕ)
  | top (j : Fin 3)
  | tip
  | row (i : I) (t : Bool) (j : Fin (n+1))
  deriving Fintype

inductive Tag (I : Type) (n : ℕ)
  | roof (j : Fin 2)
  | link (i : I) (t : Bool) (j : Fin n)
  deriving Fintype

namespace Site
variable {I : Type}

def src (i : I) : Site I n := .row i false 0

lemma src_inj : Injective (src (I:=I) (n:=n)) :=
  fun _ _ h => (row.inj h).1

def T (I : Type) (n : ℕ) : Set (Site I n) := {top 0,tip}

def miss (G : Graph) (n : ℕ) : Site G.D n → Set (Site G.D n)
  | top _ => ∅
  | tip => {top (Fin.last 2)}
  | row i t j =>
    if j = Fin.last n then
      if t then {src i} else src '' G.miss i
    else ∅

theorem loop (G : Graph) (n : ℕ) (i : Site G.D n) : i ∉ miss G n i := by
  cases i with
  | top j => simp [miss]
  | tip => simp [miss]
  | row i t j =>
    by_cases h : j = Fin.last n
    · cases t <;> simp [miss,h,src,G.loop i]
    simp [miss,h]

def list (k : Tag I n) : Set (Site I n) :=
  match k with
  | .roof j => {top j.castSucc,top j.succ}
  | .link i t j =>
    {row i t j.castSucc,row i t j.succ} ∪
    {p | (j.val = 0 ∧ p = top 0) ∨ (j.val+1 = n ∧ p = tip)}

def scheme (G : Graph) (n : ℕ) : Pattern where
  D := Site G.D n
  miss := miss G n
  loop := loop G n
  K := Tag G.D n
  group := list

def fraction (G : Graph) (n : ℕ) (P : Cap a (n+1) 1) : Graph :=
  (scheme G n).attach P.toTest

end Site
end Fraction

end
end RateCut
