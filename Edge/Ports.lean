import Edge.Lists

/-! Cancellation at a single port and at the pair carrying the marked word. -/
namespace RateCut.Source.Diagram
open Mark Equiv
open scoped Classical
noncomputable section

variable {L P Q I K : Type} [Field K] {D : Diagram L P Q} {σ : L → Perm I}
variable [Fintype L] [Fintype P] {z : Data L P I K} (hz : Good z D σ)

lemma two_terms {T V : Type} [Fintype T] [AddCommMonoid V] (f : T → V)
    {a b : T} (hn : a ≠ b) (h : ∀ j, j ≠ a → j ≠ b → f j = 0) :
    ∑ j, f j = f a + f b := by
  rw [← Finset.sum_subset (Finset.subset_univ ({a,b} : Finset T)),
    Finset.sum_pair hn]
  intro t _ ht
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at ht
  exact h t ht.1 ht.2

omit [Fintype L] in
lemma mask_pair (i : Node) {a b : P} (hn : a ≠ b)
    (h : ∀ t, D.touches i t → t ≠ a → t ≠ b → z (mask t) = 0) :
    (∑ s, D.coeff σ K i s (z (mask s))) =
      D.coeff σ K i a (z (mask a)) + D.coeff σ K i b (z (mask b)) := by
  apply two_terms _ hn
  intro t ht hu
  by_cases hh : D.touches i t
  · rw [h t hh ht hu,map_zero]
  rw [coeff_off hh,LinearMap.zero_apply]

variable (e : σ D.e = 1)

include hz e in
theorem port (s : P) (h : Quiet z (D.fromPort s)) : z (out (D.a s)) = 0 := by
  have hn := D.sides s
  have da (u) (hu : u ≠ D.e) : z (datum (D.a s) u) = 0 :=
    h _ ⟨fun _ => hu,fun he => (hn he).elim⟩
  have db (u) (hu : u ≠ D.lab s) : z (datum (D.b s) u) = 0 :=
    h _ ⟨fun he => (hn he.symm).elim,fun _ => hu⟩
  have hm (t) (ht : t ≠ s) : z (mask t) = 0 := h _ ht
  have hy := hz.weight
  rw [h weighted trivial,two_terms _ hn (fun j ha hb => Finset.sum_eq_zero fun k _ => by
      rw [h (datum j k) ⟨fun he => (ha he).elim,fun he => (hb he).elim⟩,map_zero]),
    Finset.sum_eq_single D.e (fun u _ hu => by rw [da u hu,map_zero]) (by simp),
    Finset.sum_eq_single (D.lab s) (fun u _ hu => by rw [db u hu,map_zero]) (by simp),e] at hy
  have hu := hz.output (D.b s)
  rw [h (out (D.b s)) rfl,Finset.sum_eq_single (D.lab s) (fun u _ => db u) (by simp),
    mask_one s (fun t _ => hm t)] at hu
  have h₁ := congrArg (act K (σ (D.lab s))) hu
  rw [map_zero,map_add] at h₁
  have h₂ := cancel (D:=D) (σ:=σ) (s:=s) (i:=D.a s) (j:=D.b s)
    (.inl ⟨rfl,rfl⟩) (z (mask s))
  rw [gain,ite_eq_left rfl] at h₂
  rw [hz.output,Finset.sum_eq_single D.e (fun u _ => da u) (by simp),mask_one s (fun t _ => hm t)]
  change 0 = z (datum (D.a s) D.e) + act K (σ (D.lab s)) (z (datum (D.b s) (D.lab s))) at hy
  rw [eq_neg_of_add_eq_zero_left h₂,eq_neg_of_add_eq_zero_left hy.symm,
    eq_neg_of_add_eq_zero_left h₁.symm]
  abel

include hz e in
theorem pair [Fintype I] (h : Quiet z D.fromPair)
    (mark : act K (σ (D.lab D.marked)) (z (mask D.marked)) = z (mask D.marked) →
      z (mask D.marked) = 0) : z (mask D.marked) = 0 := by
  have zero (i) (hi : i = 0 ∨ i = 2) :
      D.coeff σ K i D.unitPort (z (mask D.unitPort)) +
      D.coeff σ K i D.marked (z (mask D.marked)) = 0 := by
    have h₁ := hz.output i
    rw [h (out i) hi,Finset.sum_eq_zero (fun u _ => h (datum i u) trivial),zero_add,
      mask_pair i D.distinct (fun t _ he hm => h _ ⟨he,hm⟩)] at h₁
    exact h₁.symm
  have h₀ := zero 0 (.inl rfl)
  have h₂ := zero 2 (.inr rfl)
  simp only [coeff,D.unitEdge.1,D.unitEdge.2.1,D.markEdge.1,D.markEdge.2,↓reduceIte,
    show (0:Node) ≠ 2 by decide,LinearMap.id_apply,LinearMap.neg_apply,D.unitEdge.2.2,e,inv_one] at h₀ h₂
  change -z (mask D.unitPort) + -act K ((σ (D.lab D.marked))⁻¹) (z (mask D.marked)) = 0 at h₂
  have ht := eq_neg_of_add_eq_zero_left h₀
  rw [ht,neg_neg,← sub_eq_add_neg,sub_eq_zero] at h₂
  apply mark
  have ha := congrArg (act K (σ (D.lab D.marked))) h₂
  rw [← LinearMap.comp_apply,← product,mul_inv_cancel] at ha
  exact ha

end
end RateCut.Source.Diagram
