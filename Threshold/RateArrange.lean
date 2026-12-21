import Threshold.RatePool

/-! A single construction installs all auxiliary receivers and extends the assignment. -/

namespace RateCut
open Finset Function
open scoped Classical
noncomputable section

namespace Fraction
variable {a b c d x y z n : ℕ} {V W : Type} {r : ℝ}

lemma Test.support (P : Test) {S : Set V} {u : P.D → V} {i : P.D} {p : V}
    (h : p ∈ P.miss S u i) : p ∈ S ∨ p ∈ Set.range u := by
  by_contra! hn
  exact P.clear i hn.1 (fun j hj => False.elim (hn.2 ⟨j,Eq.symm hj⟩)) h

variable {G : Graph} {H : Pattern} {F : Frames G a}

/-- It suffices to give the primary messages and a small supporting set
for each test before its private receivers have been added. -/
def Sheltered (H : Pattern) (F : Frames G a) (C : H.D → Set (Axis G.D n)) :=
  ∀ k : H.K, ∃ (i : G.D) (A : Set (Axis G.D n)), A.ncard ≤ n+1+1 ∧
    Within A (F.space i) ∧ ∀ p ∈ H.group k, C p ⊆ A

theorem arrange (P : Cap a (n+1) 1) (L : Layout G H.miss n) (hs : Sheltered H F L.col) :
    Nonempty (Layout G (H.unknown P.toTest) n) := by
  choose i A ha hw hx using hs
  choose u hu hv using fun k => F.extend P (i k) (ha k) (hw k)
  let C : H.Wire P.toTest → Set (Axis G.D n)
    | .inl p => L.col p
    | .inr (k,j) => u k j
  refine ⟨C,?_,?_⟩
  · rintro (p|⟨k,j⟩)
    · exact L.width p
    exact (hu k j).1
  rintro (p|⟨k,j⟩)
  · obtain ⟨h1,S,T,h2,h3,h4⟩ := L.route p
    refine ⟨?_,S,T,h2,?_,h4⟩
    · rintro _ ⟨q,hq,rfl⟩
      exact h1 q hq
    rintro _ (rfl|⟨q,hq,rfl⟩)
    · exact h3 p (.inl rfl)
    exact h3 q (.inr hq)
  let J := H.basic P.toTest '' H.group k
  let e := H.ext P.toTest k
  have ha' (p) (hp : p ∈ J) : C p ⊆ A k := by
    obtain ⟨q,hq,rfl⟩ := hp
    exact hx k q hq
  refine ⟨?_,F.space (i k),F.space (i k),F.decode _,?_,hv k j⟩
  · intro p hp
    apply Set.disjoint_left.mpr
    intro w hw' hp'
    apply Set.disjoint_left.mp (hu k j).2 hw'
    exact P.transfer (S:=J) (u:=e) hp (fun h => ha' _ h hp') (by rintro m rfl; exact hp')
  intro p hp
  rcases hp with rfl|hp
  · exact hv k j
  rcases P.support (S:=J) (u:=e) (i:=j) hp with hj|⟨l,rfl⟩
  · exact fun t ht => hw k t (ha' _ hj ht)
  exact hv k l

end Fraction

end
end RateCut
