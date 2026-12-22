import LP.Scale
import Edge.Filter

/-! Polymatroid feasibility is equivalent to a finite integer certificate
    with an unspecified positive scale. -/
namespace RateCut.Cert
open scoped Classical
noncomputable section

structure Witness (G : Graph) (u v : ℕ) (s : ℕ) (a : Set G.D → ℕ) : Prop where
  positive : 0 < s
  zero : a ∅ = 0
  mono : ∀ A B, A ⊆ B → a A ≤ a B
  sub : ∀ A B, a (A ∪ B) + a (A ∩ B) ≤ a A + a B
  add : ∀ i A, a (insert i A) ≤ a A + s
  bound : (v+1)*a Set.univ ≤ u*s
  meet : ∀ i, a (insert i (G.miss i)) = a (G.miss i) + s

theorem integral (G : Graph) (u v : ℕ) :
    G.PMupper (Goal.value u v) ↔ ∃ s a, Witness G u v s a := by
  let q := (u:ℚ)/((v+1:ℕ):ℚ)
  have eq : Goal.value u v = (q:ℝ) := by simp [Goal.value,q]
  constructor
  · rw [eq]
    rintro ⟨b,h⟩
    have nn (A) : 0 ≤ b.g A := b.zero ▸ b.mono (Set.empty_subset A)
    obtain ⟨T,s,a,hs,one,hq,ha,m,bnd,ad,sb⟩ := natural _ nn q
    refine ⟨s,a,hs,?_,?_,?_,?_,?_,?_⟩
    · have he := ha ∅
      simpa [b.zero] using he.symm
    · intro A B ab
      simpa [ha] using m A B (b.mono ab)
    · intro A B
      have le := sb _ _ _ _ (b.sub A B)
      rw [map_add,map_add,ha,ha,ha,ha] at le
      exact_mod_cast le
    · intro i A
      have le := ad _ _ (b.add i A)
      rw [ha,map_add,ha,one] at le
      exact_mod_cast le
    · have le := bnd _ b.bound
      rw [ha,hq,show q = (u:ℚ)/((v+1:ℕ):ℚ) from rfl,div_mul_eq_mul_div,
        le_div_iff₀ (by positivity),mul_comm] at le
      exact_mod_cast le
    intro i
    have e := congrArg T (h i _ (G.loop i) rfl)
    rw [ha,map_add,ha,one] at e
    exact_mod_cast e
  rintro ⟨s,a,w⟩
  have pos : (0:ℝ) < s := by exact_mod_cast w.positive
  let f (A) := (a A:ℝ)/s
  have one (A) : f A + 1 = ((a A:ℝ)+s)/s := by
    rw [add_div,div_self pos.ne']
  refine ⟨⟨f,by simp [f,w.zero],?_,?_,?_,?_⟩,?_⟩
  · exact fun {_ _} h => div_le_div_of_nonneg_right (Nat.cast_le.mpr (w.mono _ _ h)) pos.le
  · intro A B
    unfold f
    rw [← add_div,← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast w.sub A B) pos.le
  · intro i A
    rw [one]
    exact div_le_div_of_nonneg_right (by exact_mod_cast w.add i A) pos.le
  · unfold f
    rw [Goal.value,div_le_div_iff₀ pos (by positivity),mul_comm]
    exact_mod_cast w.bound
  intro i J _ hj
  change J = G.miss i at hj
  subst J
  change f _ = f _ + 1
  rw [one]
  simp [f,w.meet]

end
end RateCut.Cert
