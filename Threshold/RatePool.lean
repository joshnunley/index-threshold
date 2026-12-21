import Threshold.RateWidth

/-! Every new auxiliary receiver for a cap fits in the same old frame and exterior slots. -/

namespace RateCut
open Finset Function
open scoped Classical
noncomputable section

namespace Fraction
variable {a b c d x y z n : ℕ} {V W : Type} {r : ℝ}

lemma Cap.extend (P : Cap a b c) [Finite W] {T S : Set W}
    (ht : T.ncard ≤ b+c) (hs : 2*b+a ≤ S.ncard) (hu : T ⊆ S) :
    ∃ v : P.D → Set W, P.toTest.Fits b T v ∧ ∀ i, v i ⊆ S := by
  let g : ↥S → W := Subtype.val
  have hi : Injective g := Subtype.val_injective
  have h : (g ⁻¹' T).ncard ≤ b+c := by
    rw [Set.ncard_preimage_of_injective_subset_range hi
      (show T ⊆ Set.range g from fun j hj => ⟨⟨j,hu hj⟩,rfl⟩)]
    exact ht
  obtain ⟨u,hv⟩ := P.high (g ⁻¹' T) hs h
  refine ⟨fun i => g '' u i,?_,?_⟩
  · intro i
    refine ⟨(Set.ncard_image_of_injective _ hi).trans (hv i).1,?_⟩
    rw [Set.disjoint_left]
    rintro _ ⟨j,hj,rfl⟩ hx
    apply Set.disjoint_left.mp (hv i).2 hj
    refine P.mono i id ?_ hx
    rintro k ⟨w,hw,e⟩
    exact hi e ▸ hw
  rintro i _ ⟨j,_,rfl⟩
  exact j.property

def pool {I : Type} (n : ℕ) (S : Set I) : Set (Axis I n) :=
  Sum.inl '' Set.univ ∪ Sum.inr '' S

lemma pool_card {I : Type} [Finite I] (n : ℕ) (S : Set I) :
    (pool n S).ncard = n*2 + S.ncard := by
  have hd : Disjoint (Sum.inl '' (Set.univ : Set (Fin n × Bool)) : Set (Axis I n))
      (Sum.inr '' S) := by
    rw [Set.disjoint_left]
    rintro _ ⟨x,_,rfl⟩ ⟨y,_,e⟩
    cases e
  rw [pool,Set.ncard_union_eq hd,Set.ncard_image_of_injective _ Sum.inl_injective,
      Set.ncard_image_of_injective _ Sum.inr_injective,Set.ncard_univ]
  simp

lemma pool_iff {I : Type} {S : Set I} {A : Set (Axis I n)} :
    A ⊆ pool n S ↔ Within A S := by
  constructor
  · intro h i hi
    simpa [pool] using h hi
  rintro h (j|j) hj
  · exact .inl ⟨j,Set.mem_univ _,rfl⟩
  exact .inr ⟨j,h j hj,rfl⟩

variable {G : Graph}

lemma Frames.extend (r : Frames G a) (P : Cap a (n+1) 1) {T : Set (Axis G.D n)}
    (i : G.D) (ht : T.ncard ≤ n+1+1) (hw : Within T (r.space i)) :
    ∃ v : P.D → Set (Axis G.D n),
      P.toTest.Fits (n+1) T v ∧ ∀ j, Within (v j) (r.space i) := by
  have hc : 2*(n+1)+a ≤ (pool n (r.space i)).ncard := by rw [pool_card,r.card]; omega
  obtain ⟨v,hv,h⟩ := P.extend ht hc (pool_iff.mpr hw)
  exact ⟨v,hv,fun j => pool_iff.mp (h j)⟩

end Fraction

end
end RateCut
