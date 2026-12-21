import Threshold.RateFrame

/-! Two coordinates of the old input per block, plus two shared exterior coordinates. -/

namespace RateCut
open Finset Function
open scoped Classical
noncomputable section

namespace Half
variable {I Q : Type} [AddCommGroup Q] {n : ℕ}

abbrev Packet (n : ℕ) (Q : Type) := Port n → Q × Q
abbrev Msg (I : Type) (n : ℕ) (Q : Type) := Wire I n → Q × Q

def get (x : Msg I n Q) (l : I × Bool) : Packet n Q := fun a => x (w l a)

def pad (x : Packet n Q) : Q × Q :=
  ((x .payload).1 + (x .copy).1, (x .mate).1 + (x (.test .link none)).1)

def first (x : Packet n Q) : Q × Q :=
  ((x .first).1 + (x .diagonal).1 + (x .payload).2 + (x .mate).2 +
    (x (.test .right none)).1,
    (x .first).2 + (x .diagonal).2 + (x (.test .right none)).2 +
    (x (.test .link none)).2 + (x (.test .joint none)).1)

def second (x : Packet n Q) : Q × Q :=
  ((x .second).1 + (x .diagonal).1 + (x .copy).2 + (x (.test .left none)).1,
    (x .second).2 + (x .diagonal).2 + (x (.test .left none)).2 +
    (x (.test .joint none)).2)

def tail (x : Packet n Q) (j : Fin n) : Q × Q :=
   x (.test .left (some j)) + x (.test .right (some j)) +
   x (.test .link (some j)) + x (.test .joint (some j))

def orient (b : Bool) (x : Q × Q) : Q × Q := if b then x.swap else x
def pick (b : Bool) (x : Q × Q) : Q := if b then x.2 else x.1

def exterior (b : Bool) (x : Packet n Q) := orient b (pad x)

def inner (b : Bool) (x : Packet n Q) : Axis n → Q
  | (none,t) => pick t (orient b (first x))
  | (some none,t) => pick t (second x)
  | (some (some j),t) => pick t (tail x j)

@[simp] lemma exterior_zero (b) : exterior b (0 : Packet n Q) = 0 := by
  cases b <;> ext <;> simp [exterior,pad,orient]

@[simp] lemma inner_zero (b) : inner b (0 : Packet n Q) = 0 := by
  ext ⟨j,t⟩
  rcases j with _|(_|j) <;> cases b <;> cases t <;>
    simp [inner,first,second,tail,pick,orient]

lemma exterior_sub (b) (x y : Packet n Q) :
    exterior b x - exterior b y = exterior b (x-y) := by
  cases b <;> ext <;> simp [exterior,pad,orient] <;> abel

lemma inner_sub (b) (x y : Packet n Q) :
    inner b x - inner b y = inner b (x-y) := by
  ext ⟨j,t⟩
  rcases j with _|(_|j) <;> cases b <;> cases t <;>
    simp [inner,pick,orient,first,second,tail] <;> abel

lemma interior_clear {x : Packet n Q} {b} (he : inner b x = 0) :
    first x = 0 ∧ second x = 0 ∧ ∀ j, tail x j = 0 := by
  have rp (a : Option (Option (Fin n))) : inner b x (a,false) = 0 ∧ inner b x (a,true) = 0 :=
    ⟨congrFun he _,congrFun he _⟩
  refine ⟨?_,?_,?_⟩
  · cases b
    · exact Prod.ext (rp none).1 (rp none).2
    exact Prod.ext (rp none).2 (rp none).1
  · exact Prod.ext (rp (some none)).1 (rp (some none)).2
  exact fun j => Prod.ext (rp (some (some j))).1 (rp (some (some j))).2

lemma exterior_clear {x : Packet n Q} {b} (he : exterior b x = 0) : pad x = 0 := by
  cases b
  · exact he
  exact congrArg Prod.swap he

end Half

end
end RateCut
