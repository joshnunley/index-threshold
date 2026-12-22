import Programs.Full

/-! The optimal rate as a real number, for unrestricted codes, a fixed field and all fields. -/

namespace RateCut.Cert.Rates
open Source Frames3
open scoped Classical
noncomputable section

/-- The infimum of the rates allowed by a threshold predicate. -/
def rate (B : Graph → ℝ → Prop) (G : Graph) : ℝ := sInf {r | B G r}

/-- The predicate is the closed upper half line that starts at the rate. -/
def Closed (B : Graph → ℝ → Prop) : Prop :=
  ∀ G, 0 ≤ rate B G ∧ ∀ r, B G r ↔ rate B G ≤ r

theorem closed_of {B : Graph → ℝ → Prop} (hb : Objective B)
    (up : ∀ G r s, r ≤ s → B G r → B G s)
    (lim : ∀ G r, (∀ ε : ℝ, 0 < ε → B G (r+ε)) → B G r) : Closed B := by
  intro G
  have low : ∀ r ∈ {r | B G r}, 0 ≤ r := by
    intro r hr
    obtain ⟨L⟩ := ((hb G r).2 hr).possible.limit
    exact (L.box.pos _).trans L.box.bound
  have bdd : BddBelow {r | B G r} := ⟨0,low⟩
  have full : G.AllLinear (Fintype.card G.D) := by
    intro K _ ε he
    refine ⟨G.D,Unit,inferInstance,inferInstance,inferInstance,by simp,?_,?_⟩
    · simp only [Fintype.card_unit,Nat.cast_one,mul_one]
      linarith
    let C (i : G.D) : Matrix G.D Unit K := fun s _ => if s = i then 1 else 0
    let R (i : G.D) : Matrix Unit G.D K := fun _ s => if s = i then 1 else 0
    have hm (i j : G.D) : R i * C j = if i = j then 1 else 0 := by
      ext a b
      rw [Matrix.mul_apply]
      by_cases h : i = j
      · subst j
        simp [R,C]
      simpa [R,C,h] using fun e : j = i => h e.symm
    exact ⟨⟨C,R,fun i => by rw [hm,ite_eq_left rfl]; simp,
      fun i j hj => by rw [hm,ite_eq_right (fun e : i = j => G.loop i (e ▸ hj))]⟩⟩
  have ne : {r | B G r}.Nonempty := ⟨_,(hb G _).1 full⟩
  refine ⟨le_csInf ne low,fun r => ⟨fun h => csInf_le bdd h,fun h => lim G r ?_⟩⟩
  intro ε he
  obtain ⟨s,hs,hl⟩ := exists_lt_of_csInf_lt ne (show sInf {r | B G r} < r+ε from
    lt_of_le_of_lt h (by linarith))
  exact up G s _ hl.le hs

theorem unrestricted : Closed Graph.atMost := by
  apply closed_of objectives.1
  · intro G r s h hr ε he
    obtain ⟨Q,C,fq,fc,F,hq,hF,hv⟩ := hr ε he
    exact ⟨Q,C,fq,fc,F,hq,hF,by linarith⟩
  intro G r hr ε he
  obtain ⟨Q,C,fq,fc,F,hq,hF,hv⟩ := hr (ε/2) (by linarith) (ε/2) (by linarith)
  exact ⟨Q,C,fq,fc,F,hq,hF,by linarith⟩

lemma widen {G : Graph} {K : Type} [Field K] {r s : ℝ} (h : r ≤ s) (p : Fields.Within G K r) :
    Fields.Within G K s := by
  obtain ⟨N,I,fn,fi,di,hi,hn,hf⟩ := p
  exact ⟨N,I,fn,fi,di,hi,hn.trans (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)),hf⟩

theorem fixed (K : Type) [Field K] : Closed fun G => LinearAt G K := by
  apply closed_of (objectives.2.2 K)
  · intro G r s h hr ε he
    exact widen (by linarith) (hr ε he)
  intro G r hr ε he
  exact widen (by linarith) (hr (ε/2) (by linarith) (ε/2) (by linarith))

theorem linear : Closed Fields.AnyAt := by
  apply closed_of objectives.2.1
  · intro G r s h hr ε he
    obtain ⟨K,f,hK⟩ := hr ε he
    exact ⟨K,f,widen (by linarith) hK⟩
  intro G r hr ε he
  obtain ⟨K,f,hK⟩ := hr (ε/2) (by linarith) (ε/2) (by linarith)
  exact ⟨K,f,widen (by linarith) hK⟩

lemma below {B : Graph → ℝ → Prop} (hb : Closed B) (G : Graph) (r : ℝ) :
    rate B G < r ↔ ∃ s < r, B G s :=
  ⟨fun h => ⟨_,h,((hb G).2 _).mpr le_rfl⟩,fun ⟨_,hs,h⟩ => (((hb G).2 _).mp h).trans_lt hs⟩

end
end RateCut.Cert.Rates
