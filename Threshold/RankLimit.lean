import Threshold.RateRank
import Threshold.RankSets

/-! Compactness for normalized column ranks. The field may vary with the
    approximation, even after restricting to a subsequence. -/
namespace RateCut.Block
open Module Filter Topology
open scoped Classical
noncomputable section

variable {D : Type} {Ω : Type 1} (κ : Ω → Type) [∀ a, Field (κ a)]

/-- Arbitrary field family, represented without a common ambient space. -/
def Realizes [Fintype D] (g : Set D → ℝ) :=
  ∃ (a : Ω) (V : Type) (_ : AddCommGroup V) (_ : Module (κ a) V)
    (_ : FiniteDimensional (κ a) V) (U : D → Submodule (κ a) V) (t : ℕ),
    0 < t ∧ ∀ A, g A = dim (cols U A) / t

variable [Fintype D] {r : ℝ} {P : Game D}

/-- An approximating sequence of feasible normalized ranks has a limit in
    the exact box. Realization is only asserted for the approximants. -/
theorem close_box
    (p : ∀ ε : ℝ, 0 < ε → ∃ f : Box D (r+ε), f.Meets P ∧ Realizes κ f.g) :
    ∃ b : Box D r, b.Meets P ∧
      ∀ η : ℝ, 0 < η → ∃ g : Set D → ℝ, Realizes κ g ∧ ∀ A, |g A - b.g A| < η := by
  let e (n : ℕ) := 1/((n:ℝ)+1)
  choose f hm hu using fun n => p (e n) (by unfold e; positivity)
  let u (n : ℕ) := (f n).g
  have hbox : ∀ n, u n ∈ Set.Icc (fun _ => (0:ℝ)) (fun _ => r+1) := by
    intro n
    refine ⟨fun A => (f n).pos A,fun A => ((f n).cap A).trans ?_⟩
    exact add_le_add_right (div_le_self (by norm_num) (by simp)) _
  obtain ⟨h,_,φ,hφ,hd⟩ := isCompact_Icc.tendsto_subseq hbox
  have ht (A) : Tendsto (fun n => u (φ n) A) atTop (𝓝 (h A)) :=
    tendsto_pi_nhds.mp hd A
  have he : Tendsto (fun n => r+e (φ n)) atTop (𝓝 r) := by
    simpa only [add_zero,e,Function.comp_apply] using
      (tendsto_const_nhds (x:=r)).add (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop)
  let b : Box D r := {
    g := h
    zero := tendsto_nhds_unique (ht ∅) (by simpa only [u,Box.zero] using
      (tendsto_const_nhds (x:=(0:ℝ)) (f:=atTop (α:=ℕ))))
    mono := fun {A B} hab => le_of_tendsto_of_tendsto' (ht A) (ht B)
      (fun n => (f (φ n)).mono hab)
    sub := fun A B => le_of_tendsto_of_tendsto' ((ht _).add (ht _)) ((ht A).add (ht B))
      (fun n => (f (φ n)).sub A B)
    add := fun i A => le_of_tendsto_of_tendsto' (ht _) ((ht A).add tendsto_const_nhds)
      (fun n => (f (φ n)).add i A)
    bound := le_of_tendsto_of_tendsto' (ht _) he (fun n => (f (φ n)).bound) }
  refine ⟨b,?_,?_⟩
  · intro i J hi hg
    apply tendsto_nhds_unique (ht (insert i J))
    have eq : (fun n => u (φ n) (insert i J)) = (fun n => u (φ n) J + 1) :=
      funext fun n => hm (φ n) i J hi hg
    rw [eq]
    exact (ht J).add tendsto_const_nhds
  intro η hη
  have hall : ∀ᶠ n in atTop, ∀ A, |u (φ n) A - h A| < η := by
    rw [eventually_all]
    intro A
    simpa only [Metric.mem_ball,Real.dist_eq] using
      (ht A).eventually (Metric.ball_mem_nhds _ hη)
  obtain ⟨n,hn⟩ := hall.exists
  exact ⟨_,hu (φ n),hn⟩

end
end RateCut.Block
