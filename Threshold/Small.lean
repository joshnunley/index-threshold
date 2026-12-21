import Threshold.Alignment

/-! The boundary below two, including the empty graph and negative targets. -/

namespace Threshold
open RateCut
variable {I : Type} [Fintype I] {G : Game I} {r : ℝ}

def Clear (G : Game I) := ∀ i J, i ∉ J → G i J → J = ∅

theorem below_iff (full : Proper G) (hr : r < 2) :
    Broadcast G r ↔ 0 ≤ r ∧ (Nonempty I → 1 ≤ r) ∧ Clear G := by
  classical
  constructor
  · intro p
    obtain ⟨L⟩ := p.possible.limit
    let a := L.box
    have ub : a.g Set.univ ≤ r := L.box.bound
    refine ⟨(a.pos _).trans ub,?_,?_⟩
    · rintro ⟨i⟩
      rw [← L.meets.one full i]
      exact (a.mono (Set.subset_univ _)).trans ub
    · intro i J hi hj
      rcases J.eq_empty_or_nonempty with z|⟨j,hj'⟩
      · exact z
      have d : a.g (insert i J) = a.g J + 1 := L.meets i J hi hj
      rw [← Set.singleton_union] at d
      have m := a.mono (Set.singleton_subset_iff.mpr hj')
      have t := a.mono (Set.subset_univ ({i} ∪ J))
      linarith only [m,t,d,ub,hr,L.meets.one full j]
  · rintro ⟨h,h',clear⟩ ε he
    by_cases ne : Nonempty I
    · refine ⟨ZMod 2,ZMod 2,inferInstance,inferInstance,
        fun x => ∑ i, x i,by simp [ZMod.card],?_,?_⟩
      · intro i J hi hj x y eq known
        have z := clear i J hi hj
        subst J
        rw [look_eq] at known
        have d := Finset.sum_congr (s₂ := Finset.univ.erase i) rfl
          (show ∀ k ∈ Finset.univ.erase i, x k = y k from fun k hk =>
            known k (by simpa using (Finset.mem_erase.mp hk).1))
        change (∑ i, x i) = ∑ i, y i at eq
        rw [← Finset.add_sum_erase _ x (Finset.mem_univ i),
            ← Finset.add_sum_erase _ y (Finset.mem_univ i),d] at eq
        exact add_right_cancel eq
      · rw [vol_self (by simp [ZMod.card])]
        linarith [h' ne]
    · refine ⟨Fin 2,Unit,inferInstance,inferInstance,fun _ => (),by simp,?_,?_⟩
      · exact fun i => False.elim (ne ⟨i⟩)
      · simp only [Fintype.card_unit,vol_one]
        exact add_nonneg h he.le

end Threshold
