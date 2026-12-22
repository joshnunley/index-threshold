import Threshold.SizeMirror
import Threshold.RateFour

/-! Explicit output size for the incidence construction at threshold three. -/
namespace RateCut
open Finset
open scoped Classical
noncomputable section

namespace Ports
theorem size {G : Graph} (s : Sym G) :
    Fintype.card (graph s).D = 4 * (Fintype.card G.D + arcs G) := by
  change Fintype.card (Node G × Label) = _
  have hl : Fintype.card Label = 4 := by decide
  have he (i : G.D) : Fintype.card (G.miss i) = (G.miss i).ncard := by
    rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
  rw [Fintype.card_prod,hl]
  unfold Node
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin,Size,he,sum_add_distrib,sum_const,card_univ,
    smul_eq_mul,mul_one,arcs]
  ring
end Ports

namespace Frames3

/-- The common transformation is linear in the number of original
vertices and the number of ordered missing pairs. -/
theorem size_four (G : Graph) :
    Fintype.card (four G).D = 200 * Fintype.card G.D + 8 * arcs G := by
  refine (Ports.size (G:=Mirror.graph G) (Mirror.symmetric G)).trans ?_
  rw [Mirror.vertices,Mirror.incidences]
  ring

end Frames3
end
end RateCut
