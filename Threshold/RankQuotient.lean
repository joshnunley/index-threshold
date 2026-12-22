import Threshold.RankSets

/-! The quotient can always be taken inside the span of the surviving messages.
    Its full ambient dimension and all residual subfamily ranks are explicit. -/
namespace RateCut.Block
open Module Function
open scoped Classical
noncomputable section

variable {D I K V : Type} [Field K] [AddCommGroup V] [Module K V]
    [Fintype D] [Fintype I] [FiniteDimensional K V]

lemma dim_quot (A B : Submodule K V) :
    dim (B.map A.mkQ) + dim A = dim (A ⊔ B) := by
  let W := A ⊔ B
  have hb : A.map A.mkQ = ⊥ := by
    apply bot_unique
    rintro x ⟨y,hy,rfl⟩
    change A.mkQ y = 0
    rw [← LinearMap.mem_ker,Submodule.ker_mkQ]
    exact hy
  have hm : W.map A.mkQ = B.map A.mkQ := by
    rw [show W = A ⊔ B from rfl,Submodule.map_sup,hb,bot_sup_eq]
  have hd : finrank K ↥(A.comap W.subtype) = finrank K A := by
    rw [← Submodule.finrank_map_subtype_eq,Submodule.map_comap_eq,Submodule.range_subtype,
      inf_eq_right.mpr (show A ≤ W from le_sup_left)]
  have h := (A.mkQ.comp W.subtype).finrank_range_add_finrank_ker
  rw [LinearMap.range_comp,LinearMap.ker_comp,Submodule.range_subtype,Submodule.ker_mkQ,hm,hd] at h
  unfold dim
  exact_mod_cast h

/-- Restrict to exactly the ambient space charged to the extracted encoder. -/
theorem shorten (U : D → Submodule K V) (T : Set D) (ι : I → D) :
    ∃ (Y : Type) (_ : AddCommGroup Y) (_ : Module K Y) (_ : FiniteDimensional K Y)
      (W : I → Submodule K Y),
      (finrank K Y : ℝ) + dim (cols U T) = dim (cols U (T ∪ Set.range ι)) ∧
      ∀ J : Set I, dim (cols W J) + dim (cols U T) = dim (cols U (T ∪ ι '' J)) := by
  let A := cols U T
  let H := (cols U (Set.range ι)).map A.mkQ
  let W (i : I) := ((U (ι i)).map A.mkQ).comap H.subtype
  have hi (i : I) : (W i).map H.subtype = (U (ι i)).map A.mkQ := by
    unfold W
    rw [Submodule.map_comap_eq,Submodule.range_subtype]
    exact inf_eq_right.mpr (Submodule.map_mono (le_cols U (Set.mem_range_self i)))
  refine ⟨H,inferInstance,inferInstance,inferInstance,W,?_,?_⟩
  · rw [cols_union]
    exact dim_quot A _
  intro J
  have hc : (cols W J).map H.subtype = (cols U (ι '' J)).map A.mkQ := by
    rw [cols_map,cols_image,cols_map]
    exact congrArg (fun B => cols B J) (funext hi)
  rw [cols_union]
  have he : dim (cols W J) = dim ((cols U (ι '' J)).map A.mkQ) := by
    rw [← hc]
    exact congrArg Nat.cast (H.finrank_map_subtype_eq _).symm
  rw [he]
  exact dim_quot A _

end
end RateCut.Block
