import Threshold.RateDescent

/-! Attaching independent tests while keeping a single receiver at every position. -/

namespace RateCut
open Finset Function
open scoped Classical
noncomputable section

namespace Fraction
variable {a b c d x y z n : ℕ} {V W : Type} {r : ℝ}

/-- A graph augmented by a list of sets to receive identical cap tests. -/
structure Pattern where
  D : Type
  [fin : Fintype D]
  miss : D → Set D
  loop : ∀ i, i ∉ miss i
  K : Type
  [tests : Fintype K]
  group : K → Set D

attribute [instance] Pattern.fin Pattern.tests

namespace Pattern
variable (G : Pattern) (P : Test)

abbrev Wire := G.D ⊕ G.K × P.D

def ext (i : G.K) (j : P.D) : G.Wire P := .inr (i,j)
def basic (p : G.D) : G.Wire P := .inl p

lemma ext_inj (i : G.K) : Injective (G.ext P i) :=
  fun _ _ h => (Prod.mk.inj (Sum.inr.inj h)).2

def unknown : G.Wire P → Set (G.Wire P)
  | .inl p => G.basic P '' (G.miss p)
  | .inr (i,j) => P.miss (G.basic P '' G.group i) (G.ext P i) j

def attach : Graph where
  D := G.Wire P
  miss := G.unknown P
  loop := by
    rintro (p|⟨i,j⟩)
    · simp [unknown,basic,G.loop p]
    exact P.independent (G.ext_inj P i) (fun j => by simp [ext,basic]) j

end Pattern

def pull (f : Box W r) (u : V → W) : Box V r where
  g S := f.g (u '' S)
  zero := by rw [Set.image_empty,f.zero]
  mono h := f.mono (Set.image_mono h)
  sub A B := f.merge _ _ (by rw [Set.image_union]) (by
    rintro _ ⟨j,hj,rfl⟩; exact ⟨⟨j,hj.1,rfl⟩,⟨j,hj.2,rfl⟩⟩)
  add i A := by rw [Set.image_insert_eq]; exact f.add _ _
  bound := f.cap _

structure Satisfies (G : Pattern) (a b c : ℕ) (f : Box G.D r) : Prop where
  one : ∀ i, f.g {i} = 1
  demand : ∀ i, f.g (insert i (G.miss i)) = f.g (G.miss i) + 1
  test : ∀ j, b*f.g (G.group j) + slack a b r ≤ (b:ℝ)+c

theorem Pattern.certificate (G : Pattern) (P : Cap a b c)
    (f : Box (G.Wire P.toTest) r) (hs : 0 ≤ slack a b r)
    (h : f.Meets (G.attach P.toTest).board.game) :
    Satisfies G a b c (pull f (G.basic P.toTest)) := by
  let A := G.attach P.toTest
  constructor
  · intro i
    change f.g (_ '' _) = 1
    rw [Set.image_singleton]
    exact h.one A.board.ok _
  · intro i
    change f.g (_ '' _) = f.g _ + 1
    rw [Set.image_insert_eq]
    exact h _ _ (A.loop (.inl i)) rfl
  intro j
  exact P.low f _ (G.ext P.toTest j) hs (fun k => h _ _ (A.loop (.inr (j,k))) rfl)

end Fraction

end
end RateCut
