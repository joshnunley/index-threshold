import Threshold.RateExcess

/-! All entries in an algebraic fitting representation lie in one finite extension of the base field. -/

namespace RateCut
open Finset Function
open scoped Classical
noncomputable section

namespace Frames3
open Matrix Polynomial Filter

variable {K I J L N : Type} [Field K]

variable {G : Graph} [Fintype N] [Fintype I] [DecidableEq I] [Field L]

namespace Fitting

def extend (E : Fitting G N I K) (f : K →+* L) : Fitting G N I L where
  col i := (E.col i).map f
  row i := (E.row i).map f
  self i := by
    have h := (E.self i).map f
    rwa [RingHom.map_det,RingHom.mapMatrix_apply,Matrix.map_mul] at h
  zero i j he := by
    rw [← Matrix.map_mul,E.zero i j he]
    exact Matrix.map_zero f (map_zero f)

lemma compact [Algebra K L] [Algebra.IsIntegral K L] (E : Fitting G N I L) :
    ∃ S : IntermediateField K L, FiniteDimensional K S ∧ Nonempty (Fitting G N I S) := by
  let A (v : G.D × N × I) := E.col v.1 v.2.1 v.2.2
  let B (v : G.D × I × N) := E.row v.1 v.2.1 v.2.2
  let T := Set.range A ∪ Set.range B
  let S := IntermediateField.adjoin K T
  have hT : T.Finite := (Set.finite_range A).union (Set.finite_range B)
  have : Finite ↥T := hT.to_subtype
  have hs : FiniteDimensional K S :=
    IntermediateField.finiteDimensional_adjoin (fun x _ => Algebra.IsIntegral.isIntegral x)
  let c (i : G.D) : Matrix N I S := Matrix.of fun j k =>
    ⟨E.col i j k,IntermediateField.subset_adjoin K T (.inl ⟨(i,j,k),rfl⟩)⟩
  let d (i : G.D) : Matrix I N S := Matrix.of fun j k =>
    ⟨E.row i j k,IntermediateField.subset_adjoin K T (.inr ⟨(i,j,k),rfl⟩)⟩
  let f := algebraMap S L
  have hc (i) : (c i).map f = E.col i := rfl
  have hd (i) : (d i).map f = E.row i := rfl
  refine ⟨S,hs,c,d,?_,?_⟩
  · intro i
    apply isUnit_iff_ne_zero.mpr
    intro hz
    have hm := congrArg f hz
    rw [RingHom.map_det,RingHom.mapMatrix_apply,Matrix.map_mul,hc,hd,map_zero] at hm
    exact isUnit_iff_ne_zero.mp (E.self i) hm
  intro i j he
  apply Matrix.map_injective f.injective
  simp only [Matrix.map_mul,hd,hc,E.zero i j he]
  exact (Matrix.map_zero f (map_zero f)).symm

omit [Fintype I] [DecidableEq I] in
lemma compose [Fintype J] (M : Matrix I N (Matrix J J K)) (N' : Matrix N I (Matrix J J K)) :
    Matrix.comp I N J J K M * Matrix.comp N I J J K N' = Matrix.comp I I J J K (M*N') := by
  ext ⟨a,i⟩ ⟨b,j⟩
  simp only [Matrix.mul_apply,Matrix.comp_apply,Fintype.sum_prod_type,Matrix.sum_apply]

def baseChange [Fintype J] [DecidableEq J] (E : Fitting G N I L)
    (f : L →+* Matrix J J K) : Fitting G (N × J) (I × J) K where
  col i := Matrix.comp N I J J K ((E.col i).map f)
  row i := Matrix.comp I N J J K ((E.row i).map f)
  self i := by
    rw [← Matrix.isUnit_iff_isUnit_det,compose,← Matrix.map_mul]
    have h := (Matrix.isUnit_iff_isUnit_det _).mpr (E.self i)
    exact (h.map f.mapMatrix).map (Matrix.compRingEquiv I J K)
  zero i j he := by
    rw [compose,← Matrix.map_mul,E.zero i j he,Matrix.map_zero f (map_zero f)]
    rfl

lemma descend (E : Fitting G N I (AlgebraicClosure K)) :
    ∃ m : ℕ, 0 < m ∧ Nonempty (Fitting G (N × Fin m) (I × Fin m) K) := by
  obtain ⟨S,h,⟨E'⟩⟩ := E.compact (K:=K)
  let b := Module.finBasis K S
  exact ⟨Module.finrank K S,Module.finrank_pos,
    ⟨E'.baseChange (Algebra.leftMulMatrix b).toRingHom⟩⟩

end Fitting
end Frames3

end
end RateCut
