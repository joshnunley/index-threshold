import Threshold.BlockRate

/-! A linear version of the clone encoder. For each message choose
    an embedding of its auxiliary packet into a complement. -/
namespace RateCut.Clones
open Module Function Block
open scoped Classical
noncomputable section

variable {I K X Y : Type} [Fintype I] [Field K] [AddCommGroup X] [Module K X]
    [AddCommGroup Y] [Module K Y] {k : ℕ} {G : Game I}

def addMasks (F : (I → X) →ₗ[K] Y) (R : I → (Fin k → X) →ₗ[K] Y) :
    (Pos I k → X) →ₗ[K] Y where
  toFun := masked F (fun p => R p.1 p.2)
  map_add' x y := by
    have h : aggregate (x+y) = aggregate x + aggregate y := by
      funext i
      simp [aggregate,Finset.sum_add_distrib]
    have w (i : I) : (addr (x+y) i).2 = (addr x i).2 + (addr y i).2 := rfl
    simp only [masked,h,w,show ∀ z : Pos I k → X, ∀ i, (addr z i).1 = i from fun _ _ => rfl,
      map_add,Finset.sum_add_distrib]
    abel
  map_smul' a x := by
    have h : aggregate (a • x) = a • aggregate x := by
      funext i
      simp [aggregate,Finset.smul_sum]
    have w (i : I) : (addr (a • x) i).2 = a • (addr x i).2 := rfl
    simp only [masked,h,w,show ∀ z : Pos I k → X, ∀ i, (addr z i).1 = i from fun _ _ => rfl,
      map_smul,RingHom.id_apply,smul_add,Finset.smul_sum]

lemma safe_aux {F : (I → X) →ₗ[K] Y} {R : I → (Fin k → X) →ₗ[K] Y}
    (h : ∀ i z x, R i z = piece i F x → z = 0) (u : Pos I k → X) :
    Safe F (fun p => R p.1 p.2) u := by
  intro i a b he
  change R i (addr u i).2 - R i a = F _ - F _ at he
  rw [← map_sub,← map_sub] at he
  have hd : update (aggregate u) i b - aggregate u =
      Pi.single i (b - aggregate u i) := by
    funext j
    by_cases hj : j = i
    · subst j; simp
    simp [hj]
  rw [hd] at he
  exact Prod.ext rfl (sub_eq_zero.mp (h i _ _ he))

theorem linear_aux [FiniteDimensional K X] [FiniteDimensional K Y] (p : Proper G)
    {F : (I → X) →ₗ[K] Y} (hf : Valid G F)
    (h : (k+1) * finrank K X ≤ finrank K Y) :
    ∃ U : (Pos I k → X) →ₗ[K] Y, Valid (game G k) U := by
  have hr (i : I) := avoid (Z:=Fin k → X) (piece i F) (piece_inj p hf i) (by
    rw [finrank_pi_fintype]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
    rw [add_comm,← Nat.succ_mul]
    exact h)
  choose R hR using hr
  refine ⟨addMasks F R,?_⟩
  rintro q J _ (hJ : J = miss G k q) x y he ha
  subst J
  change masked F (fun v => R v.1 v.2) x = masked F (fun v => R v.1 v.2) y at he
  rcases q with ⟨i,J|a⟩
  · exact copy_decode (i:=i) (J:=J) p hf he (look_eq.mp ha)
  apply key_decode (i:=i) a (safe_aux hR x) he
  intro z hz
  exact look_eq.mp ha z (by simp [miss,row,key]; grind)

end
end RateCut.Clones
