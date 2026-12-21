import Threshold.RateThree

/-! Compositional caps for fractional-rate receivers. -/

namespace RateCut
open Finset Function
open scoped Classical
noncomputable section

namespace Fraction
variable {a b c d x y z n : ℕ} {V W : Type} {r : ℝ}

/-- A finite set of auxiliary messages. For each such message the rule
decides membership in its interference list from membership in the original
list and in each input of the rule. This permits composition by substitution. -/
structure Test where
  D : Type
  [fin : Fintype D]
  rule : Prop → (D → Prop) → D → Prop
  mono : ∀ {s t : Prop} {u v : D → Prop} (i), (s → t) →
    (∀ j, u j → v j) → rule s u i → rule t v i
  clear : ∀ {s : Prop} {u : D → Prop} (i), ¬s →
    (∀ j, u j → j = i) → ¬rule s u i

attribute [instance] Test.fin

namespace Test

def mask (P : Test) (S : Set V) (u : P.D → Set V) (i : P.D) : Set V :=
  {w | P.rule (w ∈ S) (fun j => w ∈ u j) i}

def miss (P : Test) (S : Set V) (u : P.D → V) (i : P.D) :=
  P.mask S (fun j => {u j}) i

lemma independent (P : Test) {S : Set V} {u : P.D → V} (hi : Injective u)
    (hs : ∀ i, u i ∉ S) (i) : u i ∉ P.miss S u i :=
  P.clear i (hs i) (fun _ h => hi (Eq.symm h))

lemma transfer (P : Test) {S : Set V} {T : Set W}
    {u : P.D → V} {v : P.D → Set W} {i : P.D} {p : V} {q : W}
    (hp : p ∈ P.miss S u i) (hs : p ∈ S → q ∈ T)
    (hu : ∀ j, p = u j → q ∈ v j) : q ∈ P.mask T v i :=
  P.mono i hs hu hp

def Sat (P : Test) (f : Box V r) (S : Set V) (u : P.D → V) :=
  ∀ i, let J := P.miss S u i
       f.g (insert (u i) J) = f.g J + 1

def Fits (P : Test) (b : ℕ) (T : Set W) (v : P.D → Set W) :=
  ∀ i, (v i).ncard = b ∧ Disjoint (v i) (P.mask T v i)

lemma Sat.one {P : Test} {f : Box V r} {S : Set V} {u : P.D → V}
    (h : P.Sat f S u) (i) : f.g {u i} = 1 := by
  simpa [f.zero] using f.lower (h i) (Set.empty_subset _)

end Test

def slack (a b : ℕ) (r : ℝ) := 2*(b:ℝ) + a - b*r

/-- The bound propagates any shortfall in total rate, with the common
scale b. The upper proof only needs coordinate subsets. -/
structure Cap (a b c : ℕ) extends Test where
  low : ∀ {V : Type} {r : ℝ} (f : Box V r) (S : Set V) (u : D → V),
    0 ≤ slack a b r → toTest.Sat f S u → b*f.g S + slack a b r ≤ (b:ℝ)+c
  high : ∀ {W : Type} [Finite W] (T : Set W),
    2*b+a ≤ Nat.card W → T.ncard ≤ b+c → ∃ v : D → Set W, toTest.Fits b T v

def base (a b : ℕ) : Cap a b a where
  D := Unit
  rule s _ _ := s
  mono _ h _ := h
  clear _ h _ := h
  low := by
    intro V r f S u _ h
    have hh : f.g (insert (u ()) S) = f.g S + 1 := h ()
    have hle := f.cap (insert (u ()) S)
    rw [hh] at hle
    unfold slack
    linarith [mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg b)]
  high := by
    intro W _ T ht hc
    have he : b ≤ Tᶜ.ncard := by rw [Set.ncard_compl]; omega
    obtain ⟨B,hB,hb⟩ := Set.exists_subset_card_eq he
    exact ⟨fun _ => B,fun _ => ⟨hb,Set.disjoint_left.mpr (fun _ h => hB h)⟩⟩

end Fraction

end
end RateCut
