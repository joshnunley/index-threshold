import Threshold.DualSlots

/-! Assemble the rows and columns for the whole directed layout.
    Every missing product also vanishes in the opposite order. -/
namespace RateCut.Fraction
open Matrix
open scoped Classical
noncomputable section
namespace Dual
variable {G H : Graph} {N I K : Type} [Fintype N] [Fintype I] [DecidableEq I] [Field K]
    {n : ℕ} (E : Fields.Normal G N I K) (L : Layout G H.miss n)

def slot (p : H.D) (a : Fin (n+1)) := ((L.idx p).symm a).val
lemma mem (p : H.D) (a : Fin (n+1)) : slot L p a ∈ L.col p :=
  ((L.idx p).symm a).property
lemma unique (p : H.D) : Function.Injective (slot L p) :=
  Subtype.val_injective.comp (L.idx p).symm.injective

abbrev Width (I : Type) (n : ℕ) := Fin (n+1) × I

def bundleC (p : H.D) : Matrix (Ambient N I n) (Width I n) K :=
  Matrix.of fun j a => col E (slot L p a.1) j a.2
def bundleR (p : H.D) : Matrix (Width I n) (Ambient N I n) K :=
  Matrix.of fun a j => row E (slot L p a.1) a.2 j

lemma product (p q : H.D) (a b : Fin (n+1)) (i j : I) :
    (bundleR E L p * bundleC E L q) (a,i) (b,j) =
      (row E (slot L p a) * col E (slot L q b)) i j := rfl

variable (sym : ∀ i j, i ∈ G.miss j → j ∈ G.miss i)
include sym

lemma apart {p q : H.D} (e : q ∈ H.miss p ∨ p ∈ H.miss q ∨ q = p)
    {x y : Axis G.D n} (hx : x ∈ L.col p) (hy : y ∈ L.col q) (hne : x ≠ y) :
    row E x * col E y = 0 := by
  apply separate E x y hne
  rintro i j rfl rfl
  have hi : i ≠ j := fun h => hne (congrArg Sum.inr h)
  rcases e with h|h|rfl
  · exact (L.old_pair (.inl h) hx hy hi).elim (sym i j) id
  · exact (L.old_pair (.inl h) hy hx hi.symm).elim id (sym i j)
  exact (L.old_pair (.inr rfl) hx hy hi).elim (sym i j) id

lemma diagonal (p : H.D) : bundleR E L p * bundleC E L p = 1 := by
  ext ⟨a,i⟩ ⟨b,j⟩
  rw [product,Matrix.one_apply]
  by_cases h : a = b
  · subst b
    rw [self,Matrix.one_apply]
    simp
  have hz := apart E L sym (.inr (.inr rfl)) (mem L p a) (mem L p b)
    (fun he => h (unique L p he))
  rw [hz]
  simp [h]

lemma edge (p q : H.D) (e : q ∈ H.miss p ∨ p ∈ H.miss q) :
    bundleR E L p * bundleC E L q = 0 := by
  ext ⟨a,i⟩ ⟨b,j⟩
  have hd : Disjoint (L.col p) (L.col q) := by
    rcases e with h|h
    · exact (L.route p).1 q h
    exact ((L.route q).1 p h).symm
  have hn : slot L p a ≠ slot L q b := fun he =>
    Set.disjoint_left.mp hd (he ▸ mem L p a) (mem L q b)
  rw [product,apart E L sym (e.imp_right Or.inl) (mem L p a) (mem L q b) hn]
  rfl

end Dual
end
end RateCut.Fraction
