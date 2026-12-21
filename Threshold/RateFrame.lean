import Threshold.RateDiagonal

/-! Local coordinate frames and sparse updates to a nonlinear broadcast. -/

namespace RateCut
open Finset Function
open scoped Classical
noncomputable section

namespace Half
variable {I Q : Type} {n : ℕ} {G : Game I}

abbrev Axis (n : ℕ) := (Option (Option (Fin n))) × Bool

def origin (n : ℕ) : Axis n := (none,false)

/-- A k-tuple on which every valid broadcast is injective when
the remaining old messages are fixed. -/
structure Chart (G : Game I) (n : ℕ) where
  pt : I → Axis n → I
  first : ∀ i, pt i (origin n) = i
  inj : ∀ i, Injective (pt i)
  recover : ∀ {A B : Type} {F : (I → A) → B}, Valid G F →
    ∀ i {x y}, F x = F y → Apart (Set.range (pt i)) x y → x = y

lemma chart [Fintype I] (h : Framed G (2*(n+2))) : Nonempty (Chart G n) := by
  choose S hm hs hc using h
  have hh (i : I) : Fintype.card (Axis n) = Fintype.card ↥(S i) := by
    rw [← Nat.card_eq_fintype_card (α:=↥(S i))]
    change Fintype.card (Axis n) = (S i).ncard
    rw [hs]
    simp only [Axis,Fintype.card_prod,Fintype.card_option,Fintype.card_fin,Fintype.card_bool]
    omega
  let v (i : I) := Fintype.equivOfCardEq (hh i)
  let z (i : I) := (v i).symm (⟨i,hm i⟩ : ↥(S i))
  let E (i : I) := (Equiv.swap (origin n) (z i)).trans (v i)
  refine ⟨fun i a => (E i a).val,?_,fun i => Subtype.val_injective.comp (E i).injective,?_⟩
  · intro i
    simp [E,z]
  intro A B F hf i x y he ha
  apply hc i hf he
  intro j hj
  apply ha
  rintro ⟨p,rfl⟩
  exact hj (E i p).property

namespace Chart
variable [AddCommGroup Q] (c : Chart G n)

def put (i : I) (f : Axis n → Q) (j : I) : Q :=
  if h : j ∈ Set.range (c.pt i) then f (Classical.choose h) else 0

@[simp] lemma read (i : I) (f : Axis n → Q) (a : Axis n) :
    c.put i f (c.pt i a) = f a := by
  have he : c.pt i a ∈ Set.range (c.pt i) := ⟨a,rfl⟩
  simp only [put,he, ↓reduceDIte]
  rw [c.inj i (Classical.choose_spec he)]

lemma zero_out {i j : I} (f : Axis n → Q) (h : j ∉ Set.range (c.pt i)) :
    c.put i f j = 0 := by simp [put,h]

@[simp] lemma put_zero (i : I) : c.put (Q:=Q) i 0 = 0 := by
  ext j
  simp [put]

lemma put_sub (i : I) (x y : Axis n → Q) :
    c.put i x - c.put i y = c.put i (x-y) := by
  ext j
  by_cases h : j ∈ Set.range (c.pt i)
  · obtain ⟨a,rfl⟩ := h
    simp
  simp [c.zero_out _ h]

lemma put_add (i : I) (x y : Axis n → Q) :
    c.put i x + c.put i y = c.put i (x+y) := by
  ext j
  by_cases h : j ∈ Set.range (c.pt i)
  · obtain ⟨a,rfl⟩ := h
    simp
  simp [c.zero_out _ h]

lemma one_spot {i : I} {f : Axis n → Q} (h : ∀ a, a ≠ origin n → f a = 0) :
    c.put i f = Pi.single i (f (origin n)) := by
  ext j
  by_cases hj : j = i
  · subst j
    rw [Pi.single_eq_same]
    exact (congrArg (c.put i f) (c.first i)).symm.trans (c.read _ _ _)
  rw [Pi.single_eq_of_ne hj]
  by_cases he : j ∈ Set.range (c.pt i)
  · obtain ⟨a,rfl⟩ := he
    rw [read,h a (by rintro rfl; exact hj (c.first _))]
  exact c.zero_out _ he

end Chart
end Half

end
end RateCut
