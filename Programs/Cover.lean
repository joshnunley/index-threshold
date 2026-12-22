import Threshold.RateLimit

/-! A covering lemma for regular families. A short list of values on one set of coordinates is
    compatible with a large part of the family, and the first compatible value is a new
    coordinate that is a function of another set of coordinates. -/

namespace RateCut.Force
open Finset Function
open scoped Classical
noncomputable section

section Lists
variable {X P : Type}

/-- Greedy choice. Each new value meets a fixed fraction of what is left. -/
lemma greedy (P₀ : Finset P) (r : X → P → Prop) {θ : ℝ} (hθ : θ ≤ 1)
    (s : Finset X) (h : ∀ x ∈ s, θ * #P₀ ≤ #(P₀.filter (r x))) (hP : P₀.Nonempty) (k : ℕ) :
    ∃ c ⊆ P₀, #c ≤ k ∧
      (#(s.filter fun x => ∀ p ∈ c, ¬ r x p):ℝ) ≤ (1-θ)^k * #s := by
  induction k with
  | zero => exact ⟨∅,by simp,by simp,by simp⟩
  | succ k ih =>
    obtain ⟨c,hc,hk,hb⟩ := ih
    let R := s.filter fun x => ∀ p ∈ c, ¬ r x p
    have total : (∑ p ∈ P₀, (#(R.filter fun x => r x p):ℝ)) = ∑ x ∈ R, (#(P₀.filter (r x)):ℝ) := by
      exact_mod_cast (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s:=P₀) (t:=R)
        (fun p x => r x p))
    have low : θ * #R * #P₀ ≤ ∑ p ∈ P₀, (#(R.filter fun x => r x p):ℝ) := by
      rw [total]
      calc
        _ = ∑ _x ∈ R, θ * #P₀ := by rw [sum_const,nsmul_eq_mul]; ring
        _ ≤ _ := sum_le_sum fun x hx => h x (mem_filter.mp hx).1
    obtain ⟨p,hp,hm⟩ : ∃ p ∈ P₀, θ * #R ≤ #(R.filter fun x => r x p) := by
      by_contra! hn
      have := sum_lt_sum_of_nonempty hP hn
      rw [sum_const,nsmul_eq_mul] at this
      linarith
    refine ⟨insert p c,insert_subset hp hc,(card_insert_le _ _).trans (by omega),?_⟩
    have split : #(R.filter fun x => r x p) + #(R.filter fun x => ¬ r x p) = #R :=
      card_filter_add_card_filter_not (s:=R) (fun x => r x p)
    have same : (s.filter fun x => ∀ q ∈ insert p c, ¬ r x q) = R.filter fun x => ¬ r x p := by
      ext x
      simp only [R,mem_filter,mem_insert,forall_eq_or_imp]
      tauto
    rw [same]
    have split' : (#(R.filter fun x => r x p):ℝ) + #(R.filter fun x => ¬ r x p) = #R := by
      exact_mod_cast split
    calc
      _ ≤ (1-θ) * #R := by linarith
      _ ≤ (1-θ) * ((1-θ)^k * #s) := mul_le_mul_of_nonneg_left hb (by linarith)
      _ = _ := by ring

/-- A list of length about the inverse fraction meets at least half of the family. -/
lemma cover (P₀ : Finset P) (r : X → P → Prop) {θ : ℝ} (h0 : 0 < θ) (hθ : θ ≤ 1)
    (s : Finset X) (h : ∀ x ∈ s, θ * #P₀ ≤ #(P₀.filter (r x))) (hP : P₀.Nonempty) :
    ∃ c ⊆ P₀, (#c:ℝ) ≤ 2/θ ∧ (#s:ℝ) ≤ 2 * #(s.filter fun x => ∃ p ∈ c, r x p) := by
  obtain ⟨c,hc,hk,hb⟩ := greedy P₀ r hθ s h hP ⌈1/θ⌉₊
  have h1 : 1 ≤ 1/θ := (one_le_div h0).mpr hθ
  refine ⟨c,hc,?_,?_⟩
  · have h2 : (#c:ℝ) ≤ ⌈1/θ⌉₊ := by exact_mod_cast hk
    have h3 := (Nat.ceil_lt_add_one (show 0 ≤ 1/θ by positivity)).le
    have h4 : 2/θ = 1/θ+1/θ := by ring
    linarith
  have hp : (1-θ)^⌈1/θ⌉₊ ≤ 1/2 := by
    have he : 1-θ ≤ Real.exp (-θ) := by linarith [Real.add_one_le_exp (-θ)]
    calc
      _ ≤ (Real.exp (-θ))^⌈1/θ⌉₊ := pow_le_pow_left₀ (by linarith) he _
      _ = Real.exp (-(⌈1/θ⌉₊*θ)) := by rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ Real.exp (-1) := by
        apply Real.exp_le_exp.mpr
        have := (div_le_iff₀ h0).mp (Nat.le_ceil (1/θ))
        linarith
      _ ≤ 1/2 := by
        rw [Real.exp_neg,← one_div]
        exact one_div_le_one_div_of_le two_pos (by linarith [Real.add_one_le_exp (1:ℝ)])
  have split : (#(s.filter fun x => ∃ p ∈ c, r x p):ℝ) +
      #(s.filter fun x => ∀ p ∈ c, ¬ r x p) = #s := by
    have := card_filter_add_card_filter_not (s:=s) (fun x => ∃ p ∈ c, r x p)
    push Not at this
    exact_mod_cast this
  have := hb.trans (mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg #s))
  linarith

end Lists

variable {I Q : Type} {s t : Finset (I → Q)} {r : ℕ}

/-- A large part of a regular family has large projections. -/
lemma dense_size (reg : Regular s r) (ht : t ⊆ s) {m : ℕ} (hm : #s ≤ m * #t) (hs : s.Nonempty)
    (B : Set I) : size s B ≤ m * r * size t B := by
  have cells : ∀ x ∈ t, #(cell t (look B) x) * size s B ≤ r * #s := by
    intro x hx
    have h := reg B Set.univ x (ht hx)
    rw [size_all,Set.union_univ,size_all] at h
    exact (Nat.mul_le_mul_right _ (card_le_card (filter_subset_filter _ ht))).trans h
  have h : #t * size s B ≤ size t B * (r * #s) := fiberUpper cells
  have hp : 0 < #s := card_pos.mpr hs
  apply Nat.le_of_mul_le_mul_right _ hp
  calc
    size s B * #s ≤ size s B * (m * #t) := Nat.mul_le_mul_left _ hm
    _ = m * (#t * size s B) := by ring
    _ ≤ m * (size t B * (r * #s)) := Nat.mul_le_mul_left _ h
    _ = _ := by ring

/-- Two partial words are compatible when one word of the family extends both. -/
def Fits (s : Finset (I → Q)) (A Y : Set I) (x : I → Q) (a : A → Q) :=
  ∃ u ∈ s, look A u = a ∧ look Y u = look Y x

/-- Half of a regular family has nearly the typical number of compatible values. -/
lemma typical (reg : Regular s r) (hs : s.Nonempty) (A Y : Set I) :
    ∃ t ⊆ s, #s ≤ 2 * #t ∧ ∀ x ∈ t,
      size s (A ∪ Y) ≤ 2 * r * size s Y * #((s.image (look A)).filter (Fits s A Y x)) := by
  let n (x : I → Q) := #((s.image (look A)).filter (Fits s A Y x))
  let bad := s.filter fun x => 2 * r * size s Y * n x < size s (A ∪ Y)
  refine ⟨s \ bad,sdiff_subset,?_,?_⟩
  swap
  · intro x hx
    obtain ⟨hx,hb⟩ := mem_sdiff.mp hx
    by_contra! h
    exact hb (mem_filter.mpr ⟨hx,h⟩)
  have hY := size_pos hs Y
  have hAY := size_pos hs (A ∪ Y)
  have hn : ∀ x, #((cell s (look Y) x).image (look A)) ≤ n x := by
    intro x
    apply card_le_card
    intro a ha
    obtain ⟨u,hu,rfl⟩ := mem_image.mp ha
    obtain ⟨hu,he⟩ := cell_iff.mp hu
    exact mem_filter.mpr ⟨mem_image_of_mem _ hu,u,hu,rfl,he⟩
  -- the cell of a value on `Y` is a union of few cells of `A ∪ Y`
  have cells : ∀ x ∈ s, #(cell s (look Y) x) * size s (A ∪ Y) ≤ n x * (r * #s) := by
    intro x hx
    apply le_trans _ (Nat.mul_le_mul_right _ (hn x))
    apply fiberUpper
    intro y hy
    obtain ⟨hy,he⟩ := cell_iff.mp hy
    have h := reg (A ∪ Y) Set.univ y hy
    rw [size_all,Set.union_univ,size_all] at h
    refine (Nat.mul_le_mul_right _ (card_le_card ?_)).trans h
    intro z hz
    obtain ⟨hz,ha⟩ := cell_iff.mp hz
    obtain ⟨hz,hzx⟩ := cell_iff.mp hz
    refine cell_iff.mpr ⟨hz,look_eq.mpr ?_⟩
    rintro i (hi|hi)
    · exact look_eq.mp ha i hi
    exact look_eq.mp (hzx.trans he.symm) i hi
  have hb : #bad * (2 * size s Y * size s (A ∪ Y)) ≤ size s Y * (size s (A ∪ Y) * #s) := by
    have h1 : #bad * (2 * size s Y * size s (A ∪ Y)) ≤
        #(bad.image (look Y)) * (size s (A ∪ Y) * #s) := by
      apply fiberUpper
      intro x hx
      obtain ⟨hx,hl⟩ := mem_filter.mp hx
      calc
        _ ≤ #(cell s (look Y) x) * (2 * size s Y * size s (A ∪ Y)) :=
          Nat.mul_le_mul_right _ (card_le_card (filter_subset_filter _ (filter_subset ..)))
        _ = 2 * size s Y * (#(cell s (look Y) x) * size s (A ∪ Y)) := by ring
        _ ≤ 2 * size s Y * (n x * (r * #s)) := Nat.mul_le_mul_left _ (cells x hx)
        _ = (2 * r * size s Y * n x) * #s := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ hl.le
    exact h1.trans (Nat.mul_le_mul_right _ (card_le_card (image_subset_image (filter_subset ..))))
  have hb' : 2 * #bad ≤ #s := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hY hAY)
    calc
      _ = #bad * (2 * size s Y * size s (A ∪ Y)) := by ring
      _ ≤ _ := hb
      _ = _ := by ring
  have := card_sdiff_add_card_eq_card (show bad ⊆ s from filter_subset ..)
  omega

/-- The new family. Old coordinates keep their letters, and the new one stores a value on `A`. -/
def lift (A : Set I) (w : (I → Q) → A → Q) (x : I → Q) : Option I → Q ⊕ (A → Q)
  | none => .inr (w x)
  | some i => .inl (x i)

lemma lift_inj (A : Set I) (w : (I → Q) → A → Q) : Injective (lift A w) := by
  intro x y h
  funext i
  exact Sum.inl_injective (congrFun h (some i))

lemma look_some {A : Set I} {w : (I → Q) → A → Q} {x y : I → Q} {S : Set I} :
    look (some '' S) (lift A w x) = look (some '' S) (lift A w y) ↔ look S x = look S y := by
  rw [look_eq,look_eq,Set.forall_mem_image]
  exact forall₂_congr fun _ _ => Sum.inl_injective.eq_iff

lemma look_none {A : Set I} {w : (I → Q) → A → Q} {x y : I → Q} {S : Set I} :
    look (insert none (some '' S)) (lift A w x) = look (insert none (some '' S)) (lift A w y) ↔
      w x = w y ∧ look S x = look S y := by
  rw [← look_some (A:=A) (w:=w),look_eq,look_eq,Set.forall_mem_insert]
  exact and_congr_left fun _ => Sum.inr_injective.eq_iff

/-- The number of values of a function on a finite set. -/
def num {Ω P : Type} (s : Finset Ω) (f : Ω → P) := #(s.image f)

lemma image_card {Ω P P' : Type} (s : Finset Ω) (f : Ω → P) (g : Ω → P')
    (h : ∀ x y, f x = f y ↔ g x = g y) : num s f = num s g :=
  le_antisymm (imageOrder fun x _ y _ e => (h x y).mpr e) (imageOrder fun x _ y _ e => (h x y).mp e)

lemma size_some (A : Set I) (w : (I → Q) → A → Q) (t : Finset (I → Q)) (S : Set I) :
    size (t.image (lift A w)) (some '' S) = size t S := by
  unfold size
  rw [image_image]
  exact image_card t _ _ fun x y => look_some

lemma size_none (A : Set I) (w : (I → Q) → A → Q) (t : Finset (I → Q)) (S : Set I) :
    size (t.image (lift A w)) (insert none (some '' S)) = num t (fun x => (w x,look S x)) := by
  unfold size
  rw [image_image]
  apply image_card t
  intro x y
  rw [Prod.mk_inj]
  exact look_none

/-- The covering lemma in the form used below. -/
theorem covering (reg : Regular s r) (hr : 0 < r) (hs : s.Nonempty) (A Y : Set I) :
    ∃ (t : Finset (I → Q)) (w : (I → Q) → A → Q), t ⊆ s ∧ #s ≤ 4 * #t ∧
      num t w * size s (A ∪ Y) ≤ 4 * r * (size s Y * size s A) ∧
      ∀ t' ⊆ t, ∀ U ⊆ Y, num t' (fun x => (w x,look U x)) * size s A ≤
        num t' w * (r * size s (A ∪ U)) := by
  obtain ⟨t,ht,hst,many⟩ := typical reg hs A Y
  have hA := size_pos hs A
  have hY := size_pos hs Y
  have hAY := size_pos hs (A ∪ Y)
  have hn : (0:ℝ) < 2*r*size s Y*size s A := by positivity
  let θ : ℝ := size s (A ∪ Y) / (2*r*size s Y*size s A)
  have h0 : 0 < θ := by positivity
  have h1 : θ ≤ 1 := by
    rw [div_le_one hn]
    have h := reg.sub A Y
    have h' := size_pos hs (A ∩ Y)
    have : size s (A ∪ Y) ≤ 2*r*size s Y*size s A := by nlinarith
    exact_mod_cast this
  obtain ⟨c,_,hc,ht'⟩ := cover (s.image (look A)) (Fits s A Y) h0 h1 t (by
    intro x hx
    have h := many x hx
    have hq : (size s (A ∪ Y):ℝ) ≤
        2*r*size s Y*#((s.image (look A)).filter (Fits s A Y x)) := by exact_mod_cast h
    change θ * (size s A:ℝ) ≤ _
    have he : θ * size s A = size s (A ∪ Y) / (2*r*size s Y) := by
      simp only [θ]
      field_simp
    rw [he,div_le_iff₀ (by positivity)]
    linarith) (hs.image _)
  let w (x : I → Q) : A → Q :=
    if h : ∃ a : A → Q, a ∈ c ∧ Fits s A Y x a then h.choose else look A x
  let T := t.filter fun x => ∃ a ∈ c, Fits s A Y x a
  have hw {x} (hx : x ∈ T) : w x ∈ c ∧ Fits s A Y x (w x) := by
    have h : ∃ a : A → Q, a ∈ c ∧ Fits s A Y x a := (mem_filter.mp hx).2
    simp only [w,h,↓reduceDIte]
    exact h.choose_spec
  refine ⟨T,w,(filter_subset ..).trans ht,?_,?_,?_⟩
  · have : #t ≤ 2 * #T := by exact_mod_cast ht'
    omega
  · have hi : num T w ≤ #c := by
      apply card_le_card
      intro a ha
      obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
      exact (hw hx).1
    have hi' : (num T w:ℝ) ≤ 2/θ := le_trans (by exact_mod_cast hi) hc
    have he : 2/θ * size s (A ∪ Y) = 4*r*(size s Y*size s A) := by
      simp only [θ]
      field_simp
      ring
    have hf := mul_le_mul_of_nonneg_right hi' (Nat.cast_nonneg (size s (A ∪ Y)))
    rw [he] at hf
    exact_mod_cast hf
  intro t' ht' U hU
  refine imageFibers (s:=t') (u:=w) (v:=look U) (w:=fun x => (w x,look U x))
    (k:=size s A) (n:=r * size s (A ∪ U)) (fun x _ y _ h1 h2 => Prod.ext h1 h2) ?_
  intro x hx
  obtain ⟨-,z,hz,hza,-⟩ := hw (ht' hx)
  refine (Nat.mul_le_mul_right _ (card_le_card ?_)).trans (reg A U z hz)
  intro u hu
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hu
  obtain ⟨hy,he⟩ := cell_iff.mp hy
  obtain ⟨-,v,hv,hva,hvy⟩ := hw (ht' hy)
  refine mem_image.mpr ⟨v,cell_iff.mpr ⟨hv,?_⟩,look_eq.mpr fun i hi =>
    look_eq.mp hvy i (hU hi)⟩
  rw [hva,hza,he]

end
end RateCut.Force
