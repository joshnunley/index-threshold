import Threshold.RateChart

/-! All directed decoders can share one pairing, found by an elementary line argument. -/

namespace RateCut
open Finset Function
open scoped Classical
noncomputable section

namespace Frames3
open Matrix Polynomial Filter

variable {K I J L N : Type} [Field K]

variable [Fintype N] [Fintype I] [DecidableEq I]
namespace Chart
variable (S : Chart N I K) {H : Matrix N N K}

lemma prescribed (l m d : Matrix I N K) :
    ∃ H, S.l' H = l ∧ S.m' H = m ∧ S.d' H = d := by
  refine ⟨S.lᵀ*l + S.mᵀ*m + S.dᵀ*d,?_,?_,?_⟩
  all_goals simp only [l',m',d',Matrix.mul_add,← Matrix.mul_assoc,
    ← Matrix.transpose_mul,S.lp,S.lq,S.lb,S.mp,S.mq,S.mb,S.dp,S.dq,S.db,
    Matrix.transpose_one,Matrix.transpose_zero,Matrix.one_mul,Matrix.zero_mul,zero_add,add_zero]

lemma unit_scale {t : K} (h : t ≠ 0) :
    IsUnit (t • (1 : Matrix I I K)).det := by
  rw [Matrix.det_smul,Matrix.det_one,mul_one]
  exact isUnit_iff_ne_zero.mpr (pow_ne_zero _ h)

lemma good [Infinite K] : ∃ H, S.Ready H := by
  obtain ⟨t,ht⟩ := (Set.finite_singleton (0:K)).insert 1 |>.exists_notMem
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff,not_or] at ht
  obtain ⟨M,hl,hm,hb⟩ := S.prescribed (S.l + S.d) S.m (S.l + t • S.d)
  have hq : S.m' M * S.q = 1 := by rw [hm,S.mq]
  have h1 : S.part M = S.p := by simp [part,rm,hm,S.mp]
  have h2 : S.top M = S.b := by simp [top,rm,hm,S.mb]
  have hp : S.l' M * S.part M = 1 := by simp [h1,hl,Matrix.add_mul,S.lp,S.dp]
  have hz : S.aux M = 1 := by
    simp [aux,h2,hl,Matrix.add_mul,h1,S.lp,S.dp,S.lb,S.db]
  have h3 : S.D M = S.b - S.p := by simp [D,h1,h2,hz]
  have h4 : S.A M = S.p := by rw [A,h3,sub_sub_cancel]
  have h5 : S.d' M * S.p = 1 := by simp [hb,Matrix.add_mul,Matrix.smul_mul,S.lp,S.dp]
  have h6 : S.d' M * S.b = t • (1 : Matrix I I K) := by
    simp [hb,Matrix.add_mul,Matrix.smul_mul,S.lb,S.db]
  refine ⟨M,?_,?_,?_,?_,?_,?_⟩
  · simp [hq]
  · simp [hp]
  · simp [h5]
  · rw [h6]; exact unit_scale ht.2
  · simp [gram,h4,h5]
  rw [last,h3,Matrix.mul_sub,h6,h5]
  simpa [sub_smul] using unit_scale (I:=I) (sub_ne_zero.mpr ht.1)

theorem choose [Infinite K] [Fintype J] (S : J → Chart N I K) :
    ∃ H, ∀ j, (S j).Ready H :=
  simultaneous (P:=fun j => (S j).Ready) (fun j => (S j).flexible) (fun j => (S j).good)

end Chart
end Frames3

end
end RateCut
