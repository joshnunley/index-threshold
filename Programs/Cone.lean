import Programs.Cover

/-! Limits of normalized regular families. The class is closed under adjoining the common
    observation of three sets with vanishing conditional mutual informations. -/

namespace RateCut.Force
open Finset Function
open scoped Classical
noncomputable section

variable {I J : Type}

/-- A profile that comes from one regular family, with a large normalizer and a small error. -/
def Good (u : Set I → ℝ) (δ : ℝ) : Prop :=
  ∃ (Q : Type) (s : Finset (I → Q)) (N : ℝ) (r : ℕ), s.Nonempty ∧ 0 < N ∧ 1 ≤ δ*N ∧ 0 < r ∧
    Regular s r ∧ Real.log r ≤ δ*N ∧ ∀ S, u S = Real.log (size s S) / N

def Lim (f : Set I → ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ u, Good u δ ∧ ∀ S, |u S - f S| ≤ δ

namespace Good
variable {u : Set I → ℝ} {δ : ℝ}

lemma nonneg (h : Good u δ) (S : Set I) : 0 ≤ u S := by
  obtain ⟨Q,s,N,r,hs,hN,-,-,-,-,hu⟩ := h
  rw [hu]
  exact div_nonneg (Real.log_natCast_nonneg _) hN.le

lemma empty (h : Good u δ) : u ∅ = 0 := by
  obtain ⟨Q,s,N,r,hs,hN,-,-,-,-,hu⟩ := h
  rw [hu,size_empty hs]
  simp

lemma mono (h : Good u δ) {A B : Set I} (hab : A ⊆ B) : u A ≤ u B := by
  obtain ⟨Q,s,N,r,hs,hN,-,-,-,-,hu⟩ := h
  rw [hu,hu]
  apply div_le_div_of_nonneg_right _ hN.le
  exact Real.log_le_log (by exact_mod_cast size_pos hs A) (by exact_mod_cast size_mono s hab)

lemma sub (h : Good u δ) (A B : Set I) : u (A ∪ B) + u (A ∩ B) ≤ u A + u B + δ := by
  obtain ⟨Q,s,N,r,hs,hN,-,hr,reg,hl,hu⟩ := h
  have hp (S : Set I) : (size s S:ℝ) ≠ 0 := by exact_mod_cast (size_pos hs S).ne'
  have hr' : (r:ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  have h : (size s (A ∪ B):ℝ) * size s (A ∩ B) ≤ size s A * (r * size s B) := by
    exact_mod_cast reg.sub A B
  have h' := Real.log_le_log (by
    have := size_pos hs (A ∪ B); have := size_pos hs (A ∩ B); positivity) h
  rw [Real.log_mul (hp _) (hp _),Real.log_mul (hp _) (mul_ne_zero hr' (hp _)),
    Real.log_mul hr' (hp _)] at h'
  rw [hu,hu,hu,hu,← add_div,← add_div,div_add' _ _ _ hN.ne']
  apply div_le_div_of_nonneg_right _ hN.le
  linarith

end Good

namespace Lim
variable {f : Set I → ℝ}

lemma le_of (h : Lim f) {c x y : ℝ} (hc : 0 ≤ c)
    (H : ∀ δ : ℝ, 0 < δ → ∀ u, Good u δ → (∀ S, |u S - f S| ≤ δ) → x ≤ y + c*δ) : x ≤ y := by
  apply le_of_forall_pos_le_add
  intro ε he
  obtain ⟨u,hg,hu⟩ := h (ε/(c+1)) (by positivity)
  refine (H _ (by positivity) u hg hu).trans ?_
  have : c*(ε/(c+1)) ≤ ε := by
    rw [mul_div_assoc',div_le_iff₀ (by positivity)]
    nlinarith
  linarith

lemma empty (h : Lim f) : f ∅ = 0 := by
  apply le_antisymm
  · refine h.le_of zero_le_one fun δ _ u hg hu => ?_
    have := abs_le.mp (hu ∅)
    rw [hg.empty] at this
    linarith
  refine h.le_of zero_le_one fun δ _ u hg hu => ?_
  have := abs_le.mp (hu ∅)
  rw [hg.empty] at this
  linarith

lemma mono (h : Lim f) {A B : Set I} (hab : A ⊆ B) : f A ≤ f B := by
  refine h.le_of zero_le_two fun δ _ u hg hu => ?_
  have h1 := abs_le.mp (hu A)
  have h2 := abs_le.mp (hu B)
  linarith [hg.mono hab]

lemma sub (h : Lim f) (A B : Set I) : f (A ∪ B) + f (A ∩ B) ≤ f A + f B := by
  refine h.le_of (show (0:ℝ) ≤ 5 by norm_num) fun δ _ u hg hu => ?_
  have h1 := abs_le.mp (hu A)
  have h2 := abs_le.mp (hu B)
  have h3 := abs_le.mp (hu (A ∪ B))
  have h4 := abs_le.mp (hu (A ∩ B))
  linarith [hg.sub A B]

/-- Rename or drop coordinates. -/
lemma comap (h : Lim f) (e : J → I) : Lim fun S => f (e '' S) := by
  intro δ hδ
  obtain ⟨u,⟨Q,s,N,r,hs,hN,h1,hr,reg,hl,hu⟩,hf⟩ := h δ hδ
  have hlook (x y : I → Q) (S : Set J) :
      look S (x ∘ e) = look S (y ∘ e) ↔ look (e '' S) x = look (e '' S) y := by
    rw [look_eq,look_eq,Set.forall_mem_image]
    rfl
  have hsize (t : Finset (I → Q)) (S : Set J) : size (t.image (· ∘ e)) S = size t (e '' S) := by
    unfold size
    rw [image_image]
    exact image_card t _ _ fun x y => hlook x y S
  refine ⟨fun S => u (e '' S),⟨Q,s.image (· ∘ e),N,r,hs.image _,hN,h1,hr,?_,hl,?_⟩,
    fun S => hf _⟩
  · intro A B x hx
    obtain ⟨x,hx',rfl⟩ := mem_image.mp hx
    have hc : cell (s.image (· ∘ e)) (look A) (x ∘ e) =
        (cell s (look (e '' A)) x).image (· ∘ e) := by
      ext y
      simp only [cell_iff,mem_image]
      constructor
      · rintro ⟨⟨z,hz,rfl⟩,he⟩
        exact ⟨z,⟨hz,(hlook _ _ _).mp he⟩,rfl⟩
      rintro ⟨z,⟨hz,he⟩,rfl⟩
      exact ⟨⟨z,hz,rfl⟩,(hlook _ _ _).mpr he⟩
    rw [hc,hsize,hsize,hsize,Set.image_union]
    exact reg _ _ x hx'
  intro S
  rw [hsize]
  exact hu _

end Lim

/-- Bounded profiles have a limit that keeps all properties of the members. -/
lemma compact [Finite I] {C : ℝ} (Φ : ℝ → (Set I → ℝ) → Prop)
    (h : ∀ δ : ℝ, 0 < δ → ∃ u, Good u δ ∧ (∀ S, u S ≤ C) ∧ Φ δ u) :
    ∃ g : Set I → ℝ, ∀ δ : ℝ, 0 < δ → ∃ δ' : ℝ, 0 < δ' ∧ δ' ≤ δ ∧
      ∃ u, Good u δ' ∧ Φ δ' u ∧ ∀ S, |u S - g S| ≤ δ := by
  have := Fintype.ofFinite I
  have hp (n : ℕ) : 0 < 1/((n:ℝ)+1) := by positivity
  choose u hg hc hφ using fun n : ℕ => h _ (hp n)
  have hbox : ∀ n, u n ∈ Set.Icc (fun _ => (0:ℝ)) (fun _ => C) :=
    fun n => ⟨fun S => (hg n).nonneg S,fun S => hc n S⟩
  obtain ⟨g,_,φ,hm,hd⟩ := isCompact_Icc.tendsto_subseq hbox
  refine ⟨g,fun δ hδ => ?_⟩
  have hall : ∀ᶠ n in Filter.atTop, ∀ S, |u (φ n) S - g S| ≤ δ := by
    rw [Filter.eventually_all]
    intro S
    have hx := (tendsto_pi_nhds.mp hd S).eventually (Metric.closedBall_mem_nhds _ hδ)
    simpa only [Function.comp_apply,Metric.mem_closedBall,Real.dist_eq] using hx
  obtain ⟨n0,hn0⟩ := exists_nat_gt (1/δ)
  obtain ⟨n,hn,hl⟩ := (hall.and (Filter.eventually_ge_atTop n0)).exists
  refine ⟨_,hp (φ n),?_,u (φ n),hg _,hφ _,hn⟩
  rw [div_le_iff₀ (by positivity)]
  have h1 : (n0:ℝ) ≤ φ n := by exact_mod_cast hl.trans (hm.id_le n)
  have h2 := (div_lt_iff₀ hδ).mp (hn0.trans_le h1)
  nlinarith

/-- Logarithms of polynomial terms vanish after normalization. -/
lemma small {δ : ℝ} (hδ : 0 < δ) {C K : ℝ} (hC : 0 ≤ C) (hK : 0 ≤ K) :
    ∃ N₀ : ℝ, ∀ N ≥ N₀, 0 ≤ N → K * Real.log (C*N+1) ≤ δ*N := by
  let η := δ/(2*(K+1)*(C+1))
  have hη : 0 < η := by positivity
  refine ⟨2*(K*(η-1-Real.log η))/δ,fun N hN h0 => ?_⟩
  have hx : 0 < C*N+1 := by positivity
  have h1 := Real.log_le_sub_one_of_pos (mul_pos hx hη)
  rw [Real.log_mul hx.ne' hη.ne'] at h1
  have h2 : K * Real.log (C*N+1) ≤ K*(η-1-Real.log η) + K*(C*N*η) := by
    have := mul_le_mul_of_nonneg_left h1 hK
    linarith
  have h3 : K*(C*N*η) ≤ δ/2*N := by
    have he : K*(C*N*η) = δ/2*N*((K/(K+1))*(C/(C+1))) := by
      simp only [η]
      field_simp
    rw [he]
    have hk : K/(K+1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    have hc : C/(C+1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    have : (K/(K+1))*(C/(C+1)) ≤ 1 :=
      (mul_le_mul hk hc (by positivity) zero_le_one).trans (one_mul 1).le
    exact mul_le_of_le_one_right (by positivity) this
  have h4 : K*(η-1-Real.log η) ≤ δ/2*N := by
    have := (div_le_iff₀ hδ).mp hN
    linarith
  linarith

end
end RateCut.Force
