import Threshold.BlockRate
import Threshold.RateSendFit

/-! The operational linear definition and the fitting-matrix definition
    coincide over the original field, at each tolerance. -/
namespace RateCut
open Module Frames3
open scoped Classical
noncomputable section

variable {K X Y : Type} [Field K] [AddCommGroup X] [Module K X]
    [AddCommGroup Y] [Module K Y] [FiniteDimensional K X] [FiniteDimensional K Y]
    {G : Graph} {r : ℝ}

theorem Block.factorization {F : (G.D → X) →ₗ[K] Y} (h : Valid (single G.miss) F) :
    Nonempty (Fitting G (Fin (finrank K Y)) (Fin (finrank K X)) K) := by
  choose D hD using fun i => decoder h (G.loop i) rfl
  let x := Module.finBasis K X
  let y := Module.finBasis K Y
  refine ⟨fun i => LinearMap.toMatrix x y (piece i F),fun i => LinearMap.toMatrix y x (D i),
    ?_,?_⟩
  · intro i
    rw [← LinearMap.toMatrix_comp,(hD i).1,LinearMap.toMatrix_id,Matrix.det_one]
    exact isUnit_one
  intro i j hj
  rw [← LinearMap.toMatrix_comp,(hD i).2 j hj,map_zero]

theorem Block.from_encoder (p : Block.Rate G.board.game K r) : LinearAt G K r := by
  intro ε he
  obtain ⟨X,Y,ax,mx,fx,ay,my,fy,F,hx,hf,hs⟩ := p ε he
  refine ⟨Fin (finrank K Y),Fin (finrank K X),inferInstance,inferInstance,inferInstance,
    ?_,?_,factorization hf⟩
  · simpa using hx
  simpa using hs

theorem Block.to_encoder (p : LinearAt G K r) : Block.Rate G.board.game K r := by
  intro ε he
  obtain ⟨N,I,fn,fi,di,hi,hr,⟨E⟩⟩ := p ε he
  let F : (G.D → I → K) →ₗ[K] (N → K) :=
    { toFun := E.transmit
      map_add' := by
        intro x y
        simp only [Fitting.transmit,Pi.add_apply,map_add,Finset.sum_add_distrib]
      map_smul' := by
        intro a x
        simp only [Fitting.transmit,Pi.smul_apply,RingHom.id_apply,map_smul,Finset.smul_sum] }
  refine ⟨I → K,N → K,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,F,?_,E.valid,?_⟩
  · rwa [finrank_pi]
  rwa [finrank_pi,finrank_pi]

theorem Block.linear_iff : Block.Rate G.board.game K r ↔ LinearAt G K r :=
  ⟨from_encoder,to_encoder⟩

end
end RateCut
