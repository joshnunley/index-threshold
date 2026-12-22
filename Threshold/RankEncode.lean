import Threshold.BlockRate
import Threshold.RankLimit

/-! Build all hypotheses of the limiting rank argument from operational
    encoders over any nonempty choice of coefficient field at each tolerance. -/
namespace RateCut.Block
open Module Function
open scoped Classical
noncomputable section

variable {D K X Y : Type} [Field K] [Fintype D] [AddCommGroup X] [Module K X]
    [AddCommGroup Y] [Module K Y] [FiniteDimensional K X] [FiniteDimensional K Y]
    {P : Game D} {r : ℝ}

omit [FiniteDimensional K X] in
/-- A valid receiver is exactly separated from the interfering columns. -/
lemma gap {F : (D → X) →ₗ[K] Y} (v : Valid P F)
    {i J} (hi : i ∉ J) (hp : P i J) :
    let U := fun j => (piece j F).range
    dim (cols U (insert i J)) = dim (cols U J) + finrank K X := by
  intro U
  obtain ⟨B,hi',hb⟩ := decoder v hi hp
  have inv (x : X) : B (piece i F x) = x := LinearMap.congr_fun hi' x
  have hinj : Injective (piece i F) := LeftInverse.injective (g:=B) inv
  have le : cols U J ≤ B.ker := by
    apply cols_le.mpr
    intro j hj
    rintro _ ⟨x,rfl⟩
    exact LinearMap.congr_fun (hb j hj) x
  have dis : Disjoint (U i) (cols U J) := by
    apply Submodule.disjoint_def.mpr
    rintro _ ⟨x,rfl⟩ hx
    have hx' : B (piece i F x) = 0 := le hx
    rw [inv] at hx'
    rw [hx',map_zero]
  have h := dim_sum (U i) (cols U J)
  rw [dis.eq_bot] at h
  have hu : dim (U i) = finrank K X := congrArg Nat.cast (LinearMap.finrank_range_of_inj hinj)
  have hz : dim (⊥ : Submodule K Y) = 0 := by simp [dim]
  rw [cols_insert]
  linarith

lemma profile (F : (D → X) →ₗ[K] Y) (v : Valid P F) (h : 0 < finrank K X)
    (hy : (finrank K Y:ℝ) ≤ r * finrank K X) :
    ∃ f : Box D r, f.Meets P ∧
      ∀ A, f.g A = dim (cols (fun i => (piece i F).range) A) / finrank K X := by
  let U := fun i => (piece i F).range
  let t : ℝ := finrank K X
  have ht : 0 < t := by unfold t; exact_mod_cast h
  let g := fun A => dim (cols U A) / t
  have sub (A B) : g (A ∪ B) + g (A ∩ B) ≤ g A + g B := by
    have hm := dim_mono (le_inf (cols_mono U (Set.inter_subset_left (s:=A) (t:=B)))
      (cols_mono U Set.inter_subset_right))
    unfold g
    rw [← add_div,← add_div,cols_union]
    exact div_le_div_of_nonneg_right (by linarith [dim_sum (cols U A) (cols U B)]) ht.le
  have add (i A) : g (insert i A) ≤ g A + 1 := by
    have hu : dim (U i) ≤ t := by unfold t dim U; exact_mod_cast (piece i F).finrank_range_le
    have hn : 0 ≤ dim (U i ⊓ cols U A) := Nat.cast_nonneg _
    unfold g
    rw [cols_insert,← div_self ht.ne',← add_div]
    exact div_le_div_of_nonneg_right (by linarith [dim_sum (U i) (cols U A)]) ht.le
  have bound : g Set.univ ≤ r :=
    (div_le_iff₀ ht).mpr ((Nat.cast_le.mpr (cols U Set.univ).finrank_le).trans hy)
  refine ⟨⟨g,by simp [g,dim],fun h => div_le_div_of_nonneg_right
    (dim_mono (cols_mono U h)) ht.le,sub,add,bound⟩,?_,fun _ => rfl⟩
  intro i J hi hp
  change dim (cols U (insert i J)) / t = dim (cols U J) / t + 1
  rw [gap v hi hp, add_div]
  exact congrArg (_ + ·) (div_self ht.ne')

variable {Ω : Type 1} (κ : Ω → Type) [∀ a, Field (κ a)]

def Family (P : Game D) (r : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ a : Ω, Rate P (κ a) (r+ε)

theorem limit (p : Family κ P r) :
    ∃ b : Box D r, b.Meets P ∧
      ∀ η : ℝ, 0 < η → ∃ g : Set D → ℝ, Realizes κ g ∧ ∀ A, |g A - b.g A| < η := by
  apply close_box
  intro ε he
  obtain ⟨a,ha⟩ := p (ε/2) (by positivity)
  obtain ⟨X,Y,_,_,_,_,_,_,F,h,v,hy⟩ := ha (ε/2) (by positivity)
  rw [show r+ε/2+ε/2 = r+ε by ring] at hy
  obtain ⟨f,hf,hg⟩ := profile F v h hy
  exact ⟨f,hf,a,Y,inferInstance,inferInstance,inferInstance,_,_,h,hg⟩

end
end RateCut.Block
