import Threshold.RateFractionLow

/-! Decoding coordinate assignments composed with arbitrary nonlinear encoders. -/

namespace RateCut
open Finset Function
open scoped Classical
noncomputable section

namespace Fraction
variable {a b c d x y z n : ℕ} {V W : Type} {r : ℝ}

abbrev Axis (I : Type) (n : ℕ) := (Fin n × Bool) ⊕ I

/-- The old encoder determines all requested coordinates in T when its
inputs vary only in S. -/
def Forces (G : Graph) (S T : Set G.D) :=
  ∀ {A B : Type} {F : (G.D → A) → B}, Valid (single G.miss) F →
    ∀ {x y}, F x = F y → Apart S x y → ∀ i ∈ T, x i = y i

def Within {I : Type} (A : Set (Axis I n)) (S : Set I) :=
  ∀ i, Sum.inr i ∈ A → i ∈ S

/-- Each receiver must have a private set of transmit coordinates.
Beyond the always visible exterior coordinates, it can use any guaranteed
consequences of the old code. -/
def Route (G : Graph) (t : V → Set V) (C : V → Set (Axis G.D n)) (p : V) :=
  (∀ j ∈ t p, Disjoint (C p) (C j)) ∧
  ∃ S T, Forces G S T ∧ (∀ j ∈ insert p (t p), Within (C j) S) ∧ Within (C p) T

structure Layout (G : Graph) (t : V → Set V) (n : ℕ) where
  col : V → Set (Axis G.D n)
  width : ∀ i, (col i).ncard = n+1
  route : ∀ i, Route G t col i

namespace Layout
variable {G : Graph} {t : V → Set V} (L : Layout G t n)
    {Q B : Type} [AddCommGroup Q]

def idx (p : V) : ↥(L.col p) ≃ Fin (n+1) := Fintype.equivOfCardEq (by
  rw [Fintype.card_fin,← Nat.card_eq_fintype_card]
  exact L.width p)

def place (p : V) (v : Fin (n+1) → Q) (j : Axis G.D n) : Q :=
  if h : j ∈ L.col p then v (L.idx p ⟨j,h⟩) else 0

variable [Fintype V]

def raw (x : V → Fin (n+1) → Q) (j : Axis G.D n) := ∑ p, L.place p (x p) j
def old (x : V → Fin (n+1) → Q) (i : G.D) := L.raw x (.inr i)
def send (F : (G.D → Q) → B) (x : V → Fin (n+1) → Q) :=
  ((fun j => L.raw x (.inl j)),F (L.old x))

variable {x y : V → Fin (n+1) → Q} {p : V} {F : (G.D → Q) → B}

lemma known {S : Set G.D}
    (h : Apart (insert p (t p)) x y)
    (hc : ∀ j ∈ insert p (t p), Within (L.col j) S) :
    Apart S (L.old x) (L.old y) := by
  intro i hi
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j ∈ insert p (t p)
  · have hu : Sum.inr i ∉ L.col j := fun hh => hi (hc j hj i hh)
    simp [place,hu]
  rw [h j hj]

lemma same (hf : Valid (single G.miss) F) (he : L.send F x = L.send F y)
    (h : Apart (insert p (t p)) x y) (j : Axis G.D n) (hj : j ∈ L.col p) :
    L.raw x j = L.raw y j := by
  obtain ⟨S,T,hst,hs,ht⟩ := (L.route p).2
  cases j with
  | inl j => exact congrFun (congrArg Prod.fst he) j
  | inr i => exact hst hf (congrArg Prod.snd he) (L.known h hs) i (ht i hj)

lemma valid (hf : Valid (single G.miss) F) : Valid (single t) (L.send F) := by
  rintro p J hp (rfl : J = t p) x y he hu
  have h : Apart (insert p (t p)) x y := look_eq.mp hu
  ext k
  obtain ⟨⟨j,hj⟩,rfl⟩ := (L.idx p).surjective k
  have hr := L.same hf he h j hj
  unfold raw at hr
  rw [← sub_eq_zero, ← sum_sub_distrib,sum_eq_single p] at hr
  · simpa [place,hj] using sub_eq_zero.mp hr
  · intro i _ hi
    by_cases hh : i ∈ t p
    · have hd := Set.disjoint_left.mp ((L.route p).1 i hh) hj
      simp [place,hd]
    rw [h i (by simp [hi,hh]),sub_self]
  simp

end Layout
end Fraction

end
end RateCut
