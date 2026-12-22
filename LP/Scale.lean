import LP.Rational

/-! Preserve the weak order on finitely many nonnegative numbers,
    replacing them all with naturals at a common positive scale. -/
namespace RateCut.Cert
open scoped Classical
noncomputable section

theorem clear {ι : Type} [Fintype ι] (w : ι → ℚ) (h : ∀ i, 0 ≤ w i) :
    ∃ d : ℕ, 0 < d ∧ ∃ a : ι → ℕ, ∀ i, (a i:ℚ) = w i * d := by
  let d := ∏ i, (w i).den
  have hd : 0 < d := Finset.prod_pos fun i _ => (w i).den_pos
  refine ⟨d,hd,?_⟩
  suffices ∀ i, ∃ n : ℕ, (n:ℚ) = w i * d from Classical.axiomOfChoice this
  intro i
  obtain ⟨r,hr⟩ := Finset.dvd_prod_of_mem (fun i => (w i).den) (Finset.mem_univ i)
  refine ⟨(w i).num.toNat * r,?_⟩
  unfold d
  rw [hr,Nat.cast_mul,Nat.cast_mul,← mul_assoc,Rat.mul_den_eq_num]
  have he : ((w i).num.toNat:ℤ) = (w i).num := Int.toNat_of_nonneg (Rat.num_nonneg.mpr (h i))
  have e : ((w i).num.toNat:ℚ) = ((w i).num:ℚ) := by exact_mod_cast he
  rw [e]

theorem natural {ι : Type} [Fintype ι] (g : ι → ℝ) (hn : ∀ i, 0 ≤ g i) (q : ℚ) :
    ∃ (T : ℝ →ₗ[ℚ] ℚ) (s : ℕ) (a : ι → ℕ), 0 < s ∧ T 1 = s ∧ T q = q*s ∧
      (∀ i, T (g i) = a i) ∧ (∀ i j, g i ≤ g j → T (g i) ≤ T (g j)) ∧
      (∀ i, g i ≤ q → T (g i) ≤ T q) ∧
      (∀ i j, g i ≤ g j + 1 → T (g i) ≤ T (g j+1)) ∧
      (∀ i j k l, g i + g j ≤ g k + g l → T (g i + g j) ≤ T (g k + g l)) := by
  let R := Finset.univ.image g
  let S := insert 0 (insert (q:ℝ) (R ∪ R.image (· + 1) ∪ (R ×ˢ R).image (fun p => p.1+p.2)))
  have mem (i) : g i ∈ R := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have single (i) : g i ∈ S := by simp [S,mem]
  have plus (i) : g i + 1 ∈ S := by
    simp [S,mem]
  have pair (i j) : g i + g j ∈ S := by
    have hp : g i + g j ∈ (R ×ˢ R).image (fun p => p.1+p.2) :=
      Finset.mem_image.mpr ⟨(g i,g j),Finset.mem_product.mpr ⟨mem i,mem j⟩,rfl⟩
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_right _ hp))
  obtain ⟨f,fix,le⟩ := retraction S
  have nonneg (i) : 0 ≤ f (g i) := by
    simpa using le _ (show 0 ∈ S by simp [S]) _ (single i) (hn i)
  obtain ⟨s,hs,a,ha⟩ := clear _ nonneg
  let T := (s:ℚ) • f
  have ext (x y) (hx : x ∈ S) (hy : y ∈ S) (h : x ≤ y) : T x ≤ T y :=
    mul_le_mul_of_nonneg_left (le _ hx _ hy h) (Nat.cast_nonneg _)
  have hf : f 1 = 1 := by simpa using fix 1
  refine ⟨T,s,a,hs,by simp [T,hf],by simp [T,fix,mul_comm],?_,?_,?_,?_,?_⟩
  · intro i
    simpa [T,mul_comm] using (ha i).symm
  · exact fun i j => ext _ _ (single i) (single j)
  · exact fun i => ext _ _ (single i) (by simp [S])
  · exact fun i j => ext _ _ (single i) (plus j)
  exact fun i j k l => ext _ _ (pair i j) (pair k l)

end
end RateCut.Cert
