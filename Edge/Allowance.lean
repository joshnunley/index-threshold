import Edge.Cycles

/-! A field-independent finite bound for any fixed list of residuals. -/
namespace RateCut.Source
open Module Equiv Function
open scoped Classical
noncomputable section

variable {Q I : Type} [Fintype Q] [Fintype I]

def loss (K : Type) [Field K] (σ : Perm I) (a b : Q → Perm I) :=
  finrank K ↥(fixedSpace K σ) + ∑ q, finrank K ↥(act K (a q) - act K (b q)).range

theorem control (Q : Type) [Fintype Q] {ε : ℝ} (he : 0 < ε) :
    ∃ (d : ℕ) (ζ : ℝ), 0 < ζ ∧
      ∀ {I : Type} [Fintype I] (σ : Perm I) (a b : Q → Perm I),
      (∀ j < d, ((fixed (σ^(j+1))).card:ℝ) ≤ ζ*Fintype.card I) →
      (∀ q, ((err (a q) (b q)).card:ℝ) ≤ ζ*Fintype.card I) →
      ∀ (K : Type) [Field K], (loss K σ a b : ℝ) ≤ ε*Fintype.card I := by
  obtain ⟨d,hd⟩ := exists_nat_gt (2/ε)
  let c : ℝ := Fintype.card Q
  have hc : 0 ≤ c := Nat.cast_nonneg _
  let ζ := ε / 2 / (d+c+1)
  have hz : 0 < ζ := by unfold ζ; positivity
  have h1 : ((d:ℝ)+c)*ζ ≤ ε/2 := by
    have heq : ((d:ℝ)+c+1)*ζ = ε/2 := mul_div_cancel₀ _ (by positivity)
    linarith
  have h2 : 1/((d:ℝ)+1) ≤ ε/2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith [(div_lt_iff₀ he).mp hd]
  refine ⟨d,ζ,hz,?_⟩
  intro I fi σ a b hs ha K _
  let n : ℕ := Fintype.card I
  have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  have hm : ((n/(d+1):ℕ):ℝ) ≤ ε/2*n := by
    have h : ((n/(d+1):ℕ):ℝ)*((d:ℝ)+1) ≤ (n:ℝ) := by exact_mod_cast Nat.div_mul_le_self n (d+1)
    apply le_trans ((le_div_iff₀ (by positivity)).mpr h)
    rw [← one_mul (n:ℝ),mul_div_right_comm]
    linarith [mul_le_mul_of_nonneg_right h2 hn]
  have htotal : (∑ q, (finrank K ↥(act K (a q) - act K (b q)).range:ℝ)) ≤ c*(ζ*n) := by
    apply le_trans (Finset.sum_le_sum (s:=Finset.univ) (fun q _ =>
      (Nat.cast_le.mpr (disagreement K (a q) (b q))).trans (ha q)))
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have hs' : (finrank K ↥(fixedSpace K σ):ℝ) ≤ d*(ζ*n)+ε/2*n := by
    have ha' := Nat.cast_le (α:=ℝ) |>.mpr (ambiguity K σ d)
    rw [Nat.cast_add] at ha'
    exact ha'.trans (add_le_add (short_bound hs) hm)
  unfold loss
  rw [Nat.cast_add,Nat.cast_sum]
  change _ ≤ ε*(n:ℝ)
  linarith only [htotal,hs',mul_le_mul_of_nonneg_right h1 hn]

end
end RateCut.Source
