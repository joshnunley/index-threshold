import Threshold.FieldComparison
import Threshold.BlockFactors

/-! Disjoint unions of graphs. Rates of arbitrary codes are at most additive, also when the two
    codes use different alphabets. Dimensions of linear codes over one field split exactly. -/

namespace RateCut.Optima
open Finset Function Module Frames3 Block
open scoped Classical
noncomputable section

/-- The disjoint union, with nothing known across the two parts. -/
def pair (G H : Graph) : Graph where
  D := G.D ⊕ H.D
  miss := Sum.elim (fun i => {t | ∀ j, t = .inl j → j ∈ G.miss i})
    (fun i => {t | ∀ j, t = .inr j → j ∈ H.miss i})
  loop := by
    rintro (i|i) h
    · exact G.loop i (h i rfl)
    exact H.loop i (h i rfl)

variable {G H : Graph}

/-! Unrestricted codes. -/

/-- A code at a given rate exists for each sufficiently large alphabet. -/
lemma sized {r : ℝ} (h : G.atMost r) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ q : ℕ, N ≤ q → ∃ (B : Type) (_ : Fintype B) (F : (G.D → Fin q) → B),
      Valid (single G.miss) F ∧ 0 < Fintype.card B ∧ vol q (Fintype.card B) ≤ r+ε := by
  obtain ⟨Q,B,fq,fb,F,hq,hF,hr⟩ := h (ε/2) (by positivity)
  have : Nonempty Q := Fintype.card_pos_iff.mp (by omega)
  have hB : 0 < Fintype.card B :=
    Fintype.card_pos_iff.mpr ⟨F fun _ => Classical.arbitrary Q⟩
  set k := Fintype.card Q
  set l := Fintype.card B
  have hk : 0 < Real.log k := Real.log_pos (by exact_mod_cast hq)
  have hl : 0 ≤ Real.log l := Real.log_nonneg (by exact_mod_cast hB)
  have hr' : Real.log l ≤ (r+ε/2)*Real.log k := (div_le_iff₀ hk).mp hr
  have hp : 0 ≤ r+ε/2 := by
    by_contra! hn
    nlinarith
  obtain ⟨N,hN⟩ := exists_nat_gt (Real.exp (2*((r+ε/2)*Real.log k)/ε))
  refine ⟨max N 2,fun q hq' => ?_⟩
  have h2 : 1 < q := by omega
  have hq0 : 0 < Real.log q := Real.log_pos (by exact_mod_cast h2)
  let a := Nat.clog k q
  have ha : q ≤ k^a := Nat.le_pow_clog hq q
  have ha' : (a:ℝ)*Real.log k ≤ Real.log q + Real.log k := by
    have h0 : 0 < a := Nat.clog_pos hq h2
    have h1 := Nat.pow_pred_clog_lt_self hq h2
    have h3 : ((a-1:ℕ):ℝ)*Real.log k ≤ Real.log q := by
      rw [← Real.log_pow]
      apply Real.log_le_log (by positivity)
      exact_mod_cast h1.le
    rw [Nat.cast_sub h0] at h3
    push_cast at h3
    linarith
  obtain ⟨u⟩ : Nonempty (Fin q ↪ (Fin a → Q)) := Function.Embedding.nonempty_of_card_le (by
    simpa using ha)
  refine ⟨Fin a → B,inferInstance,fun x j => F fun i => u (x i) j,?_,?_,?_⟩
  · intro i J hi hg x y hxy hlook
    apply u.injective
    funext j
    exact validAt hF hi hg (congrFun hxy j) fun t ht =>
      congrFun (congrArg u (look_eq.mp hlook t ht)) j
  · rw [Fintype.card_fun]
    exact pow_pos hB _
  rw [Fintype.card_fun,Fintype.card_fin,vol_pow]
  have hs : 2*((r+ε/2)*Real.log k) ≤ ε*Real.log q := by
    have h1 : 2*((r+ε/2)*Real.log k)/ε ≤ Real.log q := by
      rw [Real.le_log_iff_exp_le (by positivity)]
      exact hN.le.trans (by exact_mod_cast (le_max_left N 2).trans hq')
    rw [div_le_iff₀ hε] at h1
    linarith
  change (a:ℝ)*(Real.log l/Real.log q) ≤ r+ε
  rw [← mul_div_assoc,div_le_iff₀ hq0]
  have h1 : (a:ℝ)*Real.log l ≤ a*((r+ε/2)*Real.log k) :=
    mul_le_mul_of_nonneg_left hr' (Nat.cast_nonneg a)
  have h3 := mul_le_mul_of_nonneg_left ha' hp
  linarith

theorem atMost_pair {r s : ℝ} (hG : G.atMost r) (hH : H.atMost s) :
    (pair G H).atMost (r+s) := by
  intro ε he
  obtain ⟨N,h1⟩ := sized hG (half_pos he)
  obtain ⟨M,h2⟩ := sized hH (half_pos he)
  let q := max 2 (max N M)
  have hq : 1 < q := lt_of_lt_of_le (by omega) (le_max_left 2 _)
  obtain ⟨B,fb,E,vE,pB,rE⟩ := h1 q ((le_max_left N M).trans (le_max_right _ _))
  obtain ⟨C,fc,F,vF,pC,rF⟩ := h2 q ((le_max_right N M).trans (le_max_right _ _))
  refine ⟨Fin q,B × C,inferInstance,inferInstance,
    fun x => (E (x ∘ .inl),F (x ∘ .inr)),by simpa using hq,?_,?_⟩
  · rintro (i|i) J hi (rfl : J = _) x y hxy hlook
    · refine validAt vE (G.loop i) rfl (congrArg Prod.fst hxy) fun t ht => ?_
      apply look_eq.mp hlook
      rintro (e|h)
      · exact ht (.inl (Sum.inl_injective e))
      exact ht (.inr (h t rfl))
    refine validAt vF (H.loop i) rfl (congrArg Prod.snd hxy) fun t ht => ?_
    apply look_eq.mp hlook
    rintro (e|h)
    · exact ht (.inl (Sum.inr_injective e))
    exact ht (.inr (h t rfl))
  rw [Fintype.card_fin,Fintype.card_prod,vol_prod _ pB pC]
  linarith

/-! Linear codes. -/

variable {K : Type} [Field K]

/-- A valid linear code with `d` symbols per message and `a` broadcast symbols. -/
def Sends (G : Graph) (K : Type) [Field K] (a d : ℕ) : Prop :=
  ∃ F : (G.D → Fin d → K) →ₗ[K] (Fin a → K), Valid (single G.miss) F

lemma Sends.of {X Y : Type} [AddCommGroup X] [Module K X] [FiniteDimensional K X]
    [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y] {F : (G.D → X) →ₗ[K] Y}
    (h : Valid (single G.miss) F) : Sends G K (finrank K Y) (finrank K X) := by
  let x := (Module.finBasis K X).equivFun
  let y := (Module.finBasis K Y).equivFun
  refine ⟨y.toLinearMap ∘ₗ F ∘ₗ
    (LinearEquiv.piCongrRight fun _ : G.D => x.symm).toLinearMap,?_⟩
  intro i J hi hg u v huv hlook
  apply x.symm.injective
  exact validAt h hi hg (y.injective huv) fun t ht => congrArg x.symm (look_eq.mp hlook t ht)

lemma Sends.fit {N I : Type} [Fintype N] [Fintype I] [DecidableEq I] (E : Fitting G N I K) :
    Sends G K (Fintype.card N) (Fintype.card I) := by
  let F : (G.D → I → K) →ₗ[K] (N → K) :=
    { toFun := E.transmit
      map_add' := by
        intro x y
        simp only [Fitting.transmit,Pi.add_apply,map_add,Finset.sum_add_distrib]
      map_smul' := by
        intro a x
        simp only [Fitting.transmit,Pi.smul_apply,RingHom.id_apply,map_smul,Finset.smul_sum] }
  have h := Sends.of (F:=F) E.valid
  rwa [finrank_pi,finrank_pi] at h

/-- Vectors with nonzero diagonal products that vanish at each missing pair. -/
lemma Sends.vectors {N : Type} [Fintype N] (c b : G.D → N → K)
    (self : ∀ i, ∑ t, c i t * b i t ≠ 0)
    (zero : ∀ i, ∀ j ∈ G.miss i, ∑ t, c i t * b j t = 0) :
    Sends G K (Fintype.card N) 1 := by
  let E : Fitting G N (Fin 1) K :=
    { col := fun i => Matrix.of fun t _ => b i t
      row := fun i => Matrix.of fun _ t => c i t
      self := fun i => by
        rw [Matrix.det_fin_one,isUnit_iff_ne_zero]
        exact self i
      zero := fun i j h => by
        ext
        exact zero i j h }
  simpa using Sends.fit E

lemma Sends.scale {a b : ℕ} (h : Sends G K a b) (d : ℕ) : Sends G K (d*a) (d*b) := by
  obtain ⟨F,hF⟩ := h
  let E : (G.D → Fin d → Fin b → K) →ₗ[K] (Fin d → Fin a → K) :=
    LinearMap.pi fun j => F ∘ₗ LinearMap.pi fun i =>
      (LinearMap.proj j : (Fin d → Fin b → K) →ₗ[K] (Fin b → K)) ∘ₗ
        (LinearMap.proj i : (G.D → Fin d → Fin b → K) →ₗ[K] (Fin d → Fin b → K))
  have h : Valid (single G.miss) E := by
    intro i J hi hg x y hxy hlook
    funext j
    exact validAt hF hi hg (congrFun hxy j) fun t ht =>
      congrFun (look_eq.mp hlook t ht) j
  have r := Sends.of h
  simpa only [finrank_pi_fintype,finrank_pi,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,
    finrank_self,mul_one] using r

lemma Sends.join {a b d : ℕ} (hG : Sends G K a d) (hH : Sends H K b d) :
    Sends (pair G H) K (a+b) d := by
  obtain ⟨E,hE⟩ := hG
  obtain ⟨F,hF⟩ := hH
  let T : ((pair G H).D → Fin d → K) →ₗ[K] ((Fin a → K) × (Fin b → K)) :=
    (E ∘ₗ LinearMap.funLeft K _ Sum.inl).prod (F ∘ₗ LinearMap.funLeft K _ Sum.inr)
  have h : Valid (single (pair G H).miss) T := by
    rintro (i|i) J hi (rfl : J = _) x y hxy hlook
    · refine validAt hE (G.loop i) rfl (congrArg Prod.fst hxy) fun t ht => ?_
      apply look_eq.mp hlook
      rintro (e|h)
      · exact ht (.inl (Sum.inl_injective e))
      exact ht (.inr (h t rfl))
    refine validAt hF (H.loop i) rfl (congrArg Prod.snd hxy) fun t ht => ?_
    apply look_eq.mp hlook
    rintro (e|h)
    · exact ht (.inl (Sum.inr_injective e))
    exact ht (.inr (h t rfl))
  have r := Sends.of h
  rwa [finrank_prod,finrank_pi,finrank_pi,finrank_pi,Fintype.card_fin,Fintype.card_fin,
    Fintype.card_fin] at r

/-- A linear code for a disjoint union splits, with no loss of dimension. -/
lemma Sends.split {a d : ℕ} (h : Sends (pair G H) K a d) :
    ∃ b c, Sends G K b d ∧ Sends H K c d ∧ b+c = a := by
  obtain ⟨F,hF⟩ := h
  let e := LinearEquiv.sumArrowLequivProdArrow G.D H.D K (Fin d → K)
  let left : (G.D → Fin d → K) →ₗ[K] (Fin a → K) :=
    F ∘ₗ e.symm.toLinearMap ∘ₗ LinearMap.inl K _ _
  let right : (H.D → Fin d → K) →ₗ[K] (Fin a → K) :=
    F ∘ₗ e.symm.toLinearMap ∘ₗ LinearMap.inr K _ _
  have hl (x) : left x = F (Sum.elim x 0) := rfl
  have hr (x) : right x = F (Sum.elim 0 x) := rfl
  have h1 : Valid (single G.miss) (right.range.mkQ ∘ₗ left) := by
    rintro i J hi (rfl : J = _) x y hxy hlook
    obtain ⟨z,hz⟩ := (Submodule.Quotient.eq _).mp hxy
    have he : F (Sum.elim x 0) = F (Sum.elim y z) := by
      have hs : (Sum.elim y z : G.D ⊕ H.D → Fin d → K) =
          Sum.elim y (0 : H.D → Fin d → K) + Sum.elim (0 : G.D → Fin d → K) z := by
        funext t
        cases t <;> simp
      rw [hs]
      refine Eq.trans ?_ (map_add F _ _).symm
      rw [← hl,← hl,← hr,hz]
      abel
    refine validAt (i:=.inl i) hF ((pair G H).loop (.inl i)) rfl he ?_
    rintro (t|t) ht
    · apply look_eq.mp hlook
      rintro (rfl|h)
      · exact ht (.inl rfl)
      exact ht (.inr fun j e => Sum.inl_injective e ▸ h)
    exact absurd (.inr fun j e => by cases e) ht
  have h2 : Valid (single H.miss) right.rangeRestrict := by
    rintro i J hi (rfl : J = _) x y hxy hlook
    have he : F (Sum.elim 0 x) = F (Sum.elim 0 y) := congrArg Subtype.val hxy
    refine validAt (i:=.inr i) hF ((pair G H).loop (.inr i)) rfl he ?_
    rintro (t|t) ht
    · rfl
    apply look_eq.mp hlook
    rintro (rfl|h)
    · exact ht (.inl rfl)
    exact ht (.inr fun j e => Sum.inr_injective e ▸ h)
  have r1 := Sends.of h1
  have r2 := Sends.of h2
  rw [finrank_pi,Fintype.card_fin] at r1 r2
  refine ⟨_,_,r1,r2,?_⟩
  rw [Submodule.finrank_quotient_add_finrank,finrank_pi,Fintype.card_fin]

/-- The rate over one field, in terms of dimensions. -/
lemma linear_sends {r : ℝ} : LinearAt G K r ↔ ∀ ε : ℝ, 0 < ε →
    ∃ a d : ℕ, 0 < d ∧ (a:ℝ) ≤ (r+ε)*d ∧ Sends G K a d := by
  constructor
  · intro h ε he
    obtain ⟨N,I,_,_,_,hI,hr,⟨E⟩⟩ := h ε he
    exact ⟨_,_,hI,hr,Sends.fit E⟩
  intro h ε he
  obtain ⟨a,d,hd,hr,F,hF⟩ := h ε he
  obtain ⟨E⟩ := factorization hF
  exact ⟨_,_,inferInstance,inferInstance,inferInstance,by simpa using hd,by simpa using hr,⟨E⟩⟩

end
end RateCut.Optima
