import Threshold.RateStorage

/-! Compactness of the regularized counting profiles. -/

namespace RateCut
open Finset Function
open scoped Classical
noncomputable section

open Filter Topology
variable {I : Type} [Fintype I] {G : Game I} {r : ℝ}

structure Limit (G : Game I) (r : ℝ) where
  h : Set I → ℝ
  near : ∀ ε : ℝ, 0 < ε → ∀ k : ℕ, ∃ m > k, ∃ s : Sample G r m,
    ∀ A, |H s.words A - h A| < ε

lemma Possible.limit (p : Possible G r) : Nonempty (Limit G r) := by
  let s : ∀ n : ℕ, Sample G r (n+1) := fun n => (p.sample (n+1) (by omega)).some
  let u (n : ℕ) : Set I → ℝ := H (s n).words
  have hbox : ∀ n, u n ∈ Set.Icc (fun _ => (0:ℝ)) (fun _ => (Fintype.card I:ℝ)) := by
    intro n
    refine ⟨fun A => H_nonneg _ _, fun A => H_bound (s n).ne ?_ A⟩
    rw [Fintype.card_fun,Fintype.card_fin]
    exact Nat.one_lt_pow (by omega) (s n).big
  obtain ⟨h,_,φ,hφ,hd⟩ := isCompact_Icc.tendsto_subseq hbox
  refine ⟨h,?_⟩
  intro ε he k
  have hall : ∀ᶠ n in atTop, ∀ A, |u (φ n) A - h A| < ε := by
    rw [eventually_all]
    intro A
    have hx := (tendsto_pi_nhds.mp hd A).eventually (Metric.ball_mem_nhds _ he)
    simpa only [Function.comp_apply,Metric.mem_ball,Real.dist_eq] using hx
  obtain ⟨n,hn,hl⟩ := (hall.and (eventually_ge_atTop k)).exists
  exact ⟨φ n+1,lt_of_le_of_lt (hl.trans (hφ.id_le n)) (Nat.lt_succ_self _),s _, hn⟩

namespace Limit

variable (L : Limit G r)

lemma tight (ε : ℝ) (he : 0 < ε) (k : ℕ) :
    ∃ m > k, ∃ s : Sample G r m, 3 / (m : ℝ) < ε ∧
      ∀ A, h L A - ε < H s.words A ∧ H s.words A < h L A + ε := by
  obtain ⟨n,hn⟩ := exists_nat_gt (3 / ε)
  obtain ⟨m,hm,s,hs⟩ := L.near ε he (k+n)
  refine ⟨m,by omega,s,?_,?_⟩
  · have hn' : (n:ℝ) < m := by exact_mod_cast (show n < m by omega)
    exact (div_lt_iff₀ (show (0:ℝ) < m by exact_mod_cast (show 0 < m by omega))).mpr
      (by rw [mul_comm]; exact (div_lt_iff₀ he).mp (hn.trans hn'))
  intro A
  have := abs_lt.mp (hs A)
  constructor <;> linarith

lemma dense : (Fintype.card I:ℝ) - r ≤ L.h Set.univ := by
  by_contra! hc
  obtain ⟨m,hm,s,hs,h⟩ := L.tight (((Fintype.card I:ℝ)-r-L.h Set.univ)/2) (by linarith) 0
  have ha := (h Set.univ).2
  rw [H_all,Fintype.card_fun,Fintype.card_fin] at ha
  have hc2 : (2:ℝ) / m ≤ 3 / m := div_le_div_of_nonneg_right (by norm_num) (by positivity)
  linarith [s.dense]

lemma empty : L.h ∅ = 0 := by
  by_contra hc
  obtain ⟨m,hm,s,hs,h⟩ := L.tight |L.h ∅| (abs_pos.mpr hc) 0
  have ha := h ∅
  rw [H_empty s.ne] at ha
  rcases lt_or_gt_of_ne hc with hh|hh
  · rw [abs_of_neg hh] at ha; linarith
  rw [abs_of_pos hh] at ha; linarith

lemma mono {A B} (hab : A ⊆ B) : L.h A ≤ L.h B := by
  by_contra! hc
  obtain ⟨m,hm,s,hs,h⟩ := L.tight ((L.h A-L.h B)/2) (by linarith) 0
  linarith [(h A).1,(h B).2,H_mono s.ne hab]

lemma unit (i : I) (A : Set I) : L.h (insert i A) ≤ L.h A + 1 := by
  by_contra! hc
  obtain ⟨m,hm,s,hs,h⟩ := L.tight ((L.h (insert i A)-L.h A-1)/2) (by linarith) 0
  have hq : 1 < Fintype.card (Fin m → s.Q) := by
    rw [Fintype.card_fun,Fintype.card_fin]
    exact Nat.one_lt_pow hm.ne' s.big
  linarith [(h (insert i A)).1,(h A).2,H_insert s.ne hq A i]

lemma sub (A B : Set I) : L.h (A ∪ B) + L.h (A ∩ B) ≤ L.h A + L.h B := by
  by_contra! hc
  obtain ⟨m,hm,s,hs,h⟩ := L.tight
    ((L.h (A ∪ B) + L.h (A ∩ B)-L.h A-L.h B)/5) (by linarith) 0
  have hh := H_sub (show 0 < Fintype.card s.Q ^ 3 from pow_pos (lt_trans Nat.one_pos s.big) _)
    s.ne s.reg A B
  rw [Fintype.card_fun,Fintype.card_fin,vol_scale_pow s.big hm] at hh
  norm_num at hh
  linarith [(h (A ∪ B)).1,(h (A ∩ B)).1,(h A).2,(h B).2]

lemma recovers {i J} (hi : i ∉ J) (hg : G i J) :
    L.h (insert i J)ᶜ = L.h Jᶜ := by
  refine le_antisymm (L.mono (Set.compl_subset_compl.mpr (Set.subset_insert ..))) ?_
  by_contra! hc
  obtain ⟨m,hm,s,hs,h⟩ :=
    L.tight ((L.h Jᶜ - L.h (insert i J)ᶜ)/2) (by linarith) 0
  linarith [(h Jᶜ).1,(h (insert i J)ᶜ).2,s.ok.vol_eq s.ne hi hg]

end Limit

end
end RateCut
