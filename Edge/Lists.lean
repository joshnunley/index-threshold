import Edge.Checks

/-! Exact decoding for the two classes of reversible lists and row spreading. -/
namespace RateCut.Source.Diagram
open Mark Equiv
open scoped Classical
noncomputable section

variable {L P Q I K : Type} [Field K] {D : Diagram L P Q} {σ : L → Perm I}
variable [Fintype L] [Fintype P] {z : Data L P I K} (hz : Good z D σ)

def Quiet (z : Data L P I K) (S : Set (Mark L P)) := ∀ i ∈ S, z i = 0

omit [Fintype L] in
lemma mask_vanish {i : Node} (H : ∀ s, D.touches i s → z (mask s) = 0) :
    (∑ s, D.coeff σ K i s (z (mask s))) = 0 := by
  apply Finset.sum_eq_zero
  intro s _
  by_cases h : D.touches i s
  · rw [H s h,map_zero]
  rw [coeff_off h,LinearMap.zero_apply]

omit [Fintype L] in
lemma mask_one {i : Node} (s : P)
    (H : ∀ t, D.touches i t → t ≠ s → z (mask t) = 0) :
    (∑ t, D.coeff σ K i t (z (mask t))) = D.coeff σ K i s (z (mask s)) := by
  apply Finset.sum_eq_single s _ (by simp)
  intro t _ ht
  by_cases h : D.touches i t
  · rw [H t h ht,map_zero]
  rw [coeff_off h,LinearMap.zero_apply]

include hz in
lemma row {i : Node} {p} (hp : p ∈ D.localRow i) (h : Quiet z (D.localRow i \ {p})) :
    z p = 0 := by
  cases p with
  | datum j k =>
    have eq : i = j := hp
    subst j
    have hy := hz.output i
    rw [h (out i) ⟨rfl,by simp⟩,mask_vanish (fun s hs => h _ ⟨hs,by simp⟩),
      add_zero,Finset.sum_eq_single k] at hy
    · exact hy.symm
    · exact fun u _ hu => h _ ⟨rfl,by simp [hu]⟩
    simp
  | mask s =>
    have hy := hz.output i
    rw [h (out i) ⟨rfl,by simp⟩,
      Finset.sum_eq_zero (fun k _ => h (datum i k) ⟨rfl,by simp⟩),zero_add,
      mask_one s (fun t ht hn => h _ ⟨ht,by simp [hn]⟩)] at hy
    exact coeff_inj hp hy.symm
  | out j =>
    have eq : i = j := hp
    subst j
    rw [hz.output,Finset.sum_eq_zero (fun k _ => h (datum i k) ⟨rfl,by simp⟩),
      mask_vanish (fun s hs => h _ ⟨hs,by simp⟩),zero_add]
  | _ => exact False.elim hp

include hz in
lemma check {b : Bool} {p} (hp : p ∈ globalRow L P b)
    (h : Quiet z (globalRow L P b \ {p})) : z p = 0 := by
  cases p with
  | datum i k =>
    have he (j : Node) (hj : j ≠ i) (u : L) : z (datum j u) = 0 :=
      h _ ⟨trivial,by simp [hj]⟩
    have ha (u : L) (hu : u ≠ k) : z (datum i u) = 0 :=
      h _ ⟨trivial,by simp [hu]⟩
    cases b
    · have hy := hz.total
      rw [h sum ⟨rfl,by simp⟩,Finset.sum_eq_single i
        (fun j _ hj => Finset.sum_eq_zero fun u _ => he j hj u) (by simp),
        Finset.sum_eq_single k (fun u _ hu => ha u hu) (by simp)] at hy
      exact hy.symm
    have hy := hz.weight
    rw [h weighted ⟨rfl,by simp⟩,Finset.sum_eq_single i
      (fun j _ hj => Finset.sum_eq_zero fun u _ => by rw [he j hj u,map_zero]) (by simp),
      Finset.sum_eq_single k (fun u _ hu => by rw [ha u hu,map_zero]) (by simp)] at hy
    exact act_inj _ _ hy.symm
  | sum =>
    rw [hz.total]
    exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun u _ => h _ ⟨trivial,by simp⟩
  | weighted =>
    rw [hz.weight]
    exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun u _ => by
      rw [h (datum i u) ⟨trivial,by simp⟩,map_zero]
  | _ => exact False.elim hp

include hz in
lemma spread (i) (h : Quiet z (fromSum L P i)) : z (out i) = 0 := by
  have hy := hz.total
  rw [h sum trivial,Finset.sum_eq_single i
    (fun j _ hj => Finset.sum_eq_zero fun k _ => h (datum j k) hj) (by simp)] at hy
  rw [hz.output,← hy,mask_vanish (fun s _ => h (mask s) trivial),zero_add]

end
end RateCut.Source.Diagram
