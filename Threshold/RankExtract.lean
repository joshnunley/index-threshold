import Threshold.RankEncode
import Threshold.RankCost

/-! Linear extraction from actual encoders, without a common field or an
    attainment hypothesis. The rate statement is quantified over field families. -/
namespace RateCut.Block
open Module Threshold.Repair
open scoped Classical
noncomputable section

variable {D I : Type} {Ω : Type 1} {κ : Ω → Type} [∀ a, Field (κ a)]
    [Fintype D] [Fintype I] {P : Game D} {G : Game I} {r e k : ℝ} {T : Set D} {ι : I → D}

theorem extract_at (hk : 0 ≤ k) (he : 0 < e)
    (cert : ∀ b : Box D r, b.Meets P → ∃ (ι : I → D) (T : Set D), Payload G k e ι T b ∧
      ∀ i, b.g (insert (ι i) T) = b.g T + e)
    (p : Family κ P r) : Family κ G k := by
  obtain ⟨b,hb,near⟩ := limit κ p
  obtain ⟨ι,T,w,hwidth⟩ := cert b hb
  intro ε hε
  let s := k + ε
  have hs : k < s := lt_add_of_pos_right _ hε
  obtain ⟨δ,hδ,hgap,hprice⟩ := tolerance he hk hs
  let c : ℝ := Fintype.card (Set I)
  have hc : 0 ≤ c := Nat.cast_nonneg _
  let η := δ/(6*(c+1))
  have hη : 0 < η := by unfold η; positivity
  have sm : 6*(c+1)*η ≤ δ := (mul_div_cancel₀ _ (by positivity : 6*(c+1) ≠ 0)).le
  have sm' : 2*η ≤ δ := by linarith [mul_nonneg hc hη.le]
  obtain ⟨g,⟨a,V,_,_,_,U,t,pt,hg⟩,hnear⟩ := near η hη
  have tp : 0 < (t:ℝ) := by exact_mod_cast pt
  obtain ⟨Y,_,_,_,W,hy,hw⟩ := shorten U T ι
  have close (A) : |dim (cols U A) / t - b.g A| < η := by rw [← hg]; exact hnear A
  have est (J : Set I) :
      |dim (cols W J) / t - (b.g (T ∪ ι '' J) - b.g T)| ≤ 2*η := by
    have h := congrArg (fun x : ℝ => x/t) (hw J)
    rw [add_div] at h
    obtain ⟨h₁,h₂⟩ := abs_lt.mp (close T)
    obtain ⟨h₃,h₄⟩ := abs_lt.mp (close (T ∪ ι '' J))
    rw [abs_le]
    constructor <;> linarith only [h,h₁,h₂,h₃,h₄]
  have size : (finrank (κ a) Y:ℝ) ≤ (k*e+δ)*t := by
    apply (div_le_iff₀ tp).mp
    have h := congrArg (fun x : ℝ => x/t) hy
    rw [add_div] at h
    linarith only [h,sm',w.total,(abs_lt.mp (close T)).1,(abs_lt.mp (close (T ∪ Set.range ι))).2]
  obtain ⟨width,loss⟩ := repair_bounds W pt w hwidth hη sm est
  obtain ⟨n,F,hn,hv,hf⟩ := cost W pt (hk.trans hs.le) hgap hprice size width loss
  refine ⟨a,?_⟩
  intro τ hτ
  refine ⟨(Fin n → κ a),Y,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,F,by simpa,hv,?_⟩
  rw [Module.finrank_pi,Fintype.card_fin]
  exact (div_le_iff₀ (by exact_mod_cast hn : 0 < (n:ℝ))).mp
    (hf.trans (le_add_of_nonneg_right hτ.le))

theorem extract (hk : 0 ≤ k) (he : 0 < e)
    (cert : ∀ b : Box D r, b.Meets P → Payload G k e ι T b ∧
      ∀ i, b.g (insert (ι i) T) = b.g T + e)
    (p : Family κ P r) : Family κ G k :=
  extract_at hk he (fun b hb => ⟨ι,T,cert b hb⟩) p

theorem unit (hk : 0 ≤ k) (proper : Proper G)
    (cert : ∀ b : Box D r, b.Meets P → Payload G k 1 ι T b)
    (p : Family κ P r) : Family κ G k := by
  refine extract (ι:=ι) (T:=T) hk zero_lt_one (fun b hb => ⟨cert b hb,?_⟩) p
  intro i
  obtain ⟨J,hi,hg⟩ := proper i
  have h := le_antisymm (b.add ..) ((cert b hb).inc i J hi hg)
  exact b.lower h Set.subset_union_left

end
end RateCut.Block
