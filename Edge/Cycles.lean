import Edge.Perm

/-! Bound the ambiguity of the marked symbol by fixed points of short powers.
    The argument uses only distinct coordinate evaluations on the fixed space. -/
namespace RateCut.Source
open Module Equiv Function
open scoped Classical
noncomputable section

variable {I : Type} [Fintype I]

theorem ambiguity (K : Type) [Field K] (σ : Perm I) (d : ℕ) :
    finrank K ↥(fixedSpace K σ) ≤ (short σ d).card + Fintype.card I / (d+1) := by
  let A := fixedSpace K σ
  let f (i : I) := fun x : A => x.val i
  let R := (Finset.univ \ short σ d).image f
  have have_rep (z : ↥R) : ∃ i, i ∉ short σ d ∧ f i = z.val := by
    obtain ⟨i,hi,he⟩ := Finset.mem_image.mp z.property
    exact ⟨i,(Finset.mem_sdiff.mp hi).2,he⟩
  choose p good label using have_rep
  let move (v : ↥R × Fin (d+1)) := (σ^v.2.val) (p v.1)
  have inj : Injective move := by
    rintro ⟨z,a⟩ ⟨y,b⟩ e
    change (σ^a.val) (p z) = (σ^b.val) (p y) at e
    have h : z = y := by
      apply Subtype.ext
      rw [← label z,← label y]
      funext x
      exact (invariant x (p z) a.val).symm.trans
        ((congrArg x.val e).trans (invariant x (p y) b.val))
    subst y
    have hab : a.val = b.val := by
      rcases lt_trichotomy a.val b.val with h|h|h
      · exact (longer (good z) (by omega : b.val ≤ d) h e.symm).elim
      · exact h
      exact (longer (good z) (by omega : a.val ≤ d) h e).elim
    rw [Fin.ext hab]
  have hr : Fintype.card ↥R ≤ Fintype.card I / (d+1) := by
    apply (Nat.le_div_iff_mul_le (by omega)).mpr
    simpa only [Fintype.card_prod,Fintype.card_fin] using Fintype.card_le_of_injective move inj
  let t := (restrict A (fun i : ↥(short σ d) => i.val)).prod (restrict A p)
  have ht : Injective t := by
    intro x y h
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ short σ d
    · exact congrFun (congrArg Prod.fst h) ⟨i,hi⟩
    let z : ↥R := ⟨f i,Finset.mem_image.mpr ⟨i,Finset.mem_sdiff.mpr
      ⟨Finset.mem_univ _,hi⟩,rfl⟩⟩
    have he : f (p z) x = f (p z) y := congrFun (congrArg Prod.snd h) z
    rw [label z] at he
    exact he
  have hu := t.finrank_le_finrank_of_injective ht
  rw [finrank_prod,finrank_pi,finrank_pi,Fintype.card_coe] at hu
  exact hu.trans (Nat.add_le_add_left hr _)

theorem short_bound {σ : Perm I} {d : ℕ} {ρ : ℝ}
    (h : ∀ j < d, ((fixed (σ^(j+1))).card:ℝ) ≤ ρ) :
    ((short σ d).card:ℝ) ≤ d*ρ := by
  apply le_trans (Nat.cast_le.mpr (Finset.card_biUnion_le
    (s:=Finset.range d) (t:=fun j => fixed (σ^(j+1)))))
  rw [Nat.cast_sum]
  simpa only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] using
    (Finset.sum_le_sum (s:=Finset.range d) (fun j hj => h j (Finset.mem_range.mp hj)))

end
end RateCut.Source
