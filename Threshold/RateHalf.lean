import Threshold.RateUnicast

/-! Receiving rules for the reduction 2(m-1) to m. Here m = n+3. The anchor is none. -/

namespace RateCut
open Finset Function
open scoped Classical
noncomputable section

namespace Half

inductive Check where | left | right | link | joint
  deriving DecidableEq

instance : Fintype Check := ⟨{.left,.right,.link,.joint}, by intro x; cases x <;> simp⟩

inductive Port (n : ℕ) where
  | payload | mate | first | second | diagonal | copy
  | test (c : Check) (j : Option (Fin n))
  deriving DecidableEq, Fintype

abbrev Wire (I : Type) (n : ℕ) := Option ((I × Bool) × Port n)

variable {I : Type} {n : ℕ}

def w (l : I × Bool) (a : Port n) : Wire I n := some (l,a)
def old (i : I) : Wire I n := w (i,false) .payload
def dst (i : I) : Wire I n := w (i,false) .mate

lemma w_eq {l m : I × Bool} {a b : Port n} :
    w l a = w m b ↔ l=m ∧ a=b := by simp [w]

lemma old_inj : Injective (old (I:=I) (n:=n)) := by
  intro i j e
  simpa [old,w] using e

def hide (l : I × Bool) (c : Check) : Set (Wire I n) :=
  match c with
  | .left => {none,w l .first,w l .payload,w l .mate}
  | .right => {none,w l .second,w l .copy}
  | .link => {w l .payload,w l .diagonal,w l .copy}
  | .joint => {none,w l .payload,w l .mate,w l .copy}

def testAt (l : I × Bool) (c : Check) (j : Option (Fin n)) : Wire I n :=
  w l (.test c j)

lemma fresh (l : I × Bool) (c : Check) (j : Option (Fin n)) :
    testAt l c j ∉ hide l c := by cases c <;> simp [testAt,hide,w]

lemma test_inj (l : I × Bool) (c : Check) : Injective (testAt (n:=n) l c) :=
  fun _ _ h => by simpa [testAt,w] using h

inductive Want (G : Game I) (n : ℕ) : Game (Wire I n)
  | single (p) : Want G n p ∅
  | first (l) : Want G n (w l .first) {none}
  | second (l) : Want G n (w l .second) {none,w l .first}
  | dl (l) : Want G n (w l .diagonal) {none,w l .first}
  | dr (l) : Want G n (w l .diagonal) {none,w l .second}
  | separate (i) : Want G n (old i) {w (i,true) .payload}
  | check (l c j) :
      Want G n (testAt l c j) ((hide l c ∪ Set.range (testAt l c)) \ {testAt l c j})
  | simulate (i J) (hi : i ∉ J) (h : G i J) : Want G n (dst i) (old '' J)

lemma proper (G : Game I) (n : ℕ) : Proper (Want G n) :=
  fun p => ⟨∅,by simp,Want.single p⟩

variable {G : Game I}

def price (n : ℕ) : ℝ := (n:ℝ)+3
def before (n : ℕ) : ℝ := 2*((n:ℝ)+2)

lemma hide_cap [Fintype I] (b : Box (Wire I n) (price n)) (hb : b.Meets (Want G n))
    (l : I × Bool) (c : Check) : b.g (hide l c) ≤ 2 := by
  have h := b.units_bound _ (test_inj l c) (fresh l c)
    (by intro j; exact hb _ _ (by simp) (Want.check l c j))
  rw [Fintype.card_option, Fintype.card_fin] at h
  unfold price at h
  push_cast at h
  linarith

end Half

end
end RateCut
