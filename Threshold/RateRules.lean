import Threshold.RateContract
import Threshold.RateOperational

/-! Rank rules for groups of independent messages. -/

namespace RateCut
open Finset Function
open scoped Classical
noncomputable section

variable {I : Type} {G : Game I} {r : ℝ}

def Proper (G : Game I) := ∀ i, ∃ J, i ∉ J ∧ G i J

def single (unknown : I → Set I) : Game I := fun i J => J = unknown i

def Apart {A : Type} (S : Set I) (x y : I → A) := ∀ i ∉ S, x i = y i

lemma validAt {A B : Type} {F : (I → A) → B} (hf : Valid G F)
    {i J} (hi : i ∉ J) (hg : G i J) {x y : I → A} (he : F x = F y)
    (h : Apart (insert i J) x y) : x i = y i :=
  hf i J hi hg x y he (look_eq.mpr h)

/-- An acyclic tuple ensures this local injectivity for every code. -/
def Framed (G : Game I) (k : ℕ) :=
  ∀ i, ∃ S : Set I, i ∈ S ∧ S.ncard = k ∧
    ∀ {A B : Type} {F : (I → A) → B}, Valid G F →
    ∀ {x y}, F x = F y → Apart S x y → x = y

namespace Box

variable (f : Box I r)

lemma marginal {S T : Set I} (h : S ⊆ T) (U : Set I) :
    f.g (T ∪ U) + f.g S ≤ f.g (S ∪ U) + f.g T :=
  f.merge _ _ (by grind) (by grind)

lemma lower {i : I} {J : Set I} (h : f.g (insert i J) = f.g J + 1)
    {K : Set I} (hle : K ⊆ J) : f.g (insert i K) = f.g K + 1 := by
  have hm := f.merge (insert i K) J (U:=insert i J) (T:=K) (by grind) (by grind)
  exact le_antisymm (f.add _ _) (by linarith)

lemma Meets.one {f : Box I r} (hf : f.Meets G) (p : Proper G) (i : I) :
    f.g {i} = 1 := by
  obtain ⟨J,hi,hg⟩ := p i
  simpa [f.zero] using f.lower (hf i J hi hg) (Set.empty_subset _)

lemma units [Finite I] (A U : Set I)
    (hb : ∀ i ∈ U, f.g (insert i ((A ∪ U) \ {i})) = f.g ((A ∪ U) \ {i}) + 1)
    (hd : Disjoint A U) : f.g (A ∪ U) = f.g A + U.ncard := by
  suffices ∀ S : Set I, S ⊆ U → f.g (A ∪ S) = f.g A + S.ncard from this U Set.Subset.rfl
  intro S h
  induction S,Set.toFinite S using Set.Finite.induction_on with
  | empty => simp
  | @insert i S hi _ ih =>
    obtain ⟨hiu,hsu⟩ := Set.insert_subset_iff.mp h
    have hn := Set.disjoint_right.mp hd hiu
    have hc : A ∪ S ⊆ (A ∪ U) \ {i} := by grind
    rw [show A ∪ insert i S = insert i (A ∪ S) by grind,
      f.lower (hb i hiu) hc,ih hsu,Set.ncard_insert_of_notMem hi]
    push_cast
    ring

lemma extend {J K : Set I} {i : I}
    (h : f.g (insert i J) = f.g J) (hk : J ⊆ K) :
    f.g (insert i K) = f.g K := by
  have hm := f.merge (insert i J) K (U:=insert i K) (T:=J) (by grind) (by grind)
  exact le_antisymm (by linarith) (f.mono (Set.subset_insert ..))

lemma units_bound [Finite I] {S : Set I} {A : Type} [Fintype A] (φ : A → I)
    (hi : Injective φ) (hd : ∀ a, φ a ∉ S)
    (hb : ∀ a, let J := (S ∪ Set.range φ) \ {φ a}
       f.g (insert (φ a) J) = f.g J + 1) :
    f.g S + Fintype.card A ≤ r := by
  have hu := f.units S (Set.range φ)
    (by rintro _ ⟨a,rfl⟩; exact hb a)
    (by rw [Set.disjoint_right]; rintro _ ⟨a,rfl⟩; exact hd a)
  rw [Set.ncard_range_of_injective hi,Nat.card_eq_fintype_card] at hu
  exact hu ▸ f.cap (S ∪ Set.range φ)

end Box

end
end RateCut
