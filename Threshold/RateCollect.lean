import Threshold.RateSymFit

/-! A fit over an extension field first lives over a finitely generated subalgebra. -/

namespace RateCut
open Finset Function
open scoped Classical
noncomputable section

namespace Fields
open Frames3 Matrix Module

variable {G : Graph} {I N K L : Type} [Fintype N] [Fintype I] [DecidableEq I]
/-- Identity diagonal blocks, so passage to an arbitrary residue field is safe. -/
structure Normal (G : Graph) (N I R : Type) [CommRing R] [Fintype N] [Fintype I] [DecidableEq I] where
  col : G.D → Matrix N I R
  row : G.D → Matrix I N R
  self : ∀ i, row i * col i = 1
  zero : ∀ i j, j ∈ G.miss i → row i * col j = 0

namespace Normal
variable {R T : Type} [CommRing R] [CommRing T] [Field K]

def ofFit (A : Fitting G N I K) : Normal G N I K where
  col := A.col
  row i := (A.row i*A.col i)⁻¹*A.row i
  self i := by rw [Matrix.mul_assoc,Matrix.nonsing_inv_mul _ (A.self i)]
  zero i j h := by rw [Matrix.mul_assoc,A.zero i j h,Matrix.mul_zero]

def fit (A : Normal G N I K) : Fitting G N I K where
  col := A.col
  row := A.row
  self i := by simp [A.self]
  zero := A.zero

def map (A : Normal G N I R) (f : R →+* T) : Normal G N I T where
  col i := (A.col i).map f
  row i := (A.row i).map f
  self i := by rw [← Matrix.map_mul,A.self]; exact Matrix.map_one f (map_zero f) (map_one f)
  zero i j h := by rw [← Matrix.map_mul,A.zero _ _ h]; exact Matrix.map_zero f (map_zero f)

lemma collect [Algebra R K] (A : Normal G N I K) :
    ∃ B : Subalgebra R K, Algebra.FiniteType R B ∧ Nonempty (Normal G N I B) := by
  let U (v : G.D × N × I) := A.col v.1 v.2.1 v.2.2
  let V (v : G.D × I × N) := A.row v.1 v.2.1 v.2.2
  let T := Set.range U ∪ Set.range V
  let B := Algebra.adjoin R T
  have ht : T.Finite := (Set.finite_range U).union (Set.finite_range V)
  let C (i : G.D) : Matrix N I B := Matrix.of fun j k =>
    ⟨A.col i j k,Algebra.subset_adjoin (.inl ⟨(i,j,k),rfl⟩)⟩
  let D (i : G.D) : Matrix I N B := Matrix.of fun j k =>
    ⟨A.row i j k,Algebra.subset_adjoin (.inr ⟨(i,j,k),rfl⟩)⟩
  let f := B.val.toRingHom
  have hf : Function.Injective f := Subtype.val_injective
  have hc (i) : (C i).map f = A.col i := rfl
  have hd (i) : (D i).map f = A.row i := rfl
  refine ⟨B,Algebra.FiniteType.adjoin_of_finite ht,C,D,?_,?_⟩
  · intro i
    apply Matrix.map_injective hf
    simp only [Matrix.map_mul,hc,hd,A.self,Matrix.map_one f (map_zero f) (map_one f)]
  intro i j h
  apply Matrix.map_injective hf
  simp only [Matrix.map_mul,hc,hd,A.zero i j h,Matrix.map_zero f (map_zero f)]

end Normal
end Fields

end
end RateCut
