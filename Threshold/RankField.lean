import Threshold.RankDirected
import Threshold.BlockFactors
import Threshold.FieldComparison

/-! Specialize the same rank theorem to a fixed field and to the
    infimum over all fields. No field is required to attain an infimum. -/
namespace RateCut.Block
open Frames3
open scoped Classical
noncomputable section

variable {G : Graph} {r : ℝ} {K : Type} [Field K]

structure Scalar where
  carrier : Type
  [field : Field carrier]

attribute [instance] Scalar.field

theorem fixed_iff :
    Family (fun _ : PUnit.{2} => K) G.board.game r ↔ LinearAt G K r := by
  rw [← linear_iff]
  constructor
  · intro p ε he
    obtain ⟨_,ha⟩ := p (ε/2) (by positivity)
    have h := ha (ε/2) (by positivity)
    rwa [show r+ε/2+ε/2 = r+ε by ring] at h
  intro p ε he
  exact ⟨PUnit.unit,p.raise (le_add_of_nonneg_right he.le)⟩

theorem fields_iff : Family Scalar.carrier G.board.game r ↔ Fields.AnyAt G r := by
  constructor
  · intro p ε he
    obtain ⟨a,ha⟩ := p (ε/2) (by positivity)
    have h := from_encoder (G:=G) ha (ε/2) (by positivity)
    rw [show r+ε/2+ε/2 = r+ε by ring] at h
    exact ⟨a.carrier,a.field,h⟩
  intro p ε he
  obtain ⟨L,f,N,I,fn,fi,di,hi,hn,hf⟩ := p ε he
  have h : LinearAt G L (r+ε) := by
    intro τ hτ
    exact ⟨N,I,fn,fi,di,hi,hn.trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right hτ.le) (Nat.cast_nonneg _)),hf⟩
  exact ⟨@Scalar.mk L f,to_encoder h⟩

end
end RateCut.Block
