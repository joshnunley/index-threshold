import Threshold.RateParts

/-! Finite projections and approximate submodularity using sizes of fibers. -/

namespace RateCut
open Finset Function
open scoped Classical
noncomputable section

variable {I Q : Type}

def look (J : Set I) (x : I → Q) : J → Q := fun i => x i
lemma look_eq {J : Set I} {x y : I → Q} :
    look J x = look J y ↔ ∀ i ∈ J, x i = y i := by
  constructor
  · exact fun h i hi => congrFun h ⟨i,hi⟩
  · exact fun h => funext fun i => h i i.property

def size (s : Finset (I → Q)) (J : Set I) := #(s.image (look J))

variable {s t : Finset (I → Q)} {A B : Set I}

lemma size_mono (s : Finset (I → Q)) (h : A ⊆ B) : size s A ≤ size s B :=
  imageOrder (fun _ _ _ _ he => look_eq.mpr (fun i hi => look_eq.mp he i (h hi)))

lemma size_pos (hs : s.Nonempty) (A : Set I) : 0 < size s A :=
  Finset.card_pos.mpr (hs.image _)

@[simp] lemma size_all (s : Finset (I → Q)) : size s Set.univ = #s :=
  card_image_of_injective _ fun _ _ he => funext fun i => look_eq.mp he i trivial

lemma size_empty (hs : s.Nonempty) : size s ∅ = 1 := by
  obtain ⟨x,hx⟩ := hs
  have he : s.image (look (∅ : Set I)) = {look ∅ x} := by
    ext z
    constructor
    · intro hz
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
      exact mem_singleton.mpr (look_eq.mpr (by simp))
    rintro h
    rw [mem_singleton.mp h]
    exact mem_image_of_mem _ hx
  unfold size
  convert (congrArg Finset.card he).trans (card_singleton _) using 1
  congr 2
  exact Subsingleton.elim _ _

lemma size_insert [Fintype Q] (s : Finset (I → Q)) (i : I) (A : Set I) :
    size s (insert i A) ≤ size s A * Fintype.card Q := by
  have h := imageFibers (s:=s) (u:=look A) (v:=fun x => x i) (w:=look (insert i A))
    (k:=1) (n:=Fintype.card Q) (by
      intro x _ y _ he ho
      apply look_eq.mpr
      rintro j (rfl|hj)
      · exact ho
      exact look_eq.mp he j hj)
    (by intro x _; simpa only [mul_one] using card_le_univ ((cell s (look A) x).image fun y => y i))
  exact (mul_one _).symm.le.trans h

def Regular (s : Finset (I → Q)) (r : ℕ) :=
  ∀ (A B : Set I) x, x ∈ s →
    size (cell s (look A) x) B * size s A ≤ r * size s (A ∪ B)

lemma Regular.sub {r : ℕ} (h : Regular s r) (A B : Set I) :
    size s (A ∪ B) * size s (A ∩ B) ≤ size s A * (r * size s B) := by
  apply imageFibers (u:=look A) (v:=look B)
  · intro x _ y _ he hf
    apply look_eq.mpr
    rintro i (hi|hi)
    · exact look_eq.mp he i hi
    exact look_eq.mp hf i hi
  intro x hx
  have hc : cell s (look A) x ⊆ cell s (look (A ∩ B)) x := by
    intro y hy
    obtain ⟨h1,h2⟩ := cell_iff.mp hy
    exact cell_iff.mpr ⟨h1,look_eq.mpr (fun i hi => look_eq.mp h2 i hi.1)⟩
  have e : (A ∩ B) ∪ B = B := by aesop
  exact (Nat.mul_le_mul_right _ (card_le_card (image_mono (f:=look B) hc))).trans
    (by have hh := h (A ∩ B) B x hx; rw [e] at hh; exact hh)

lemma regular_of_buckets (ht : s ⊆ t)
    {c m : ℕ} (hsize : #t ≤ m * #s)
    (p : Set I → ℕ) (hp : ∀ A, 0 < p A)
    (bounds : ∀ A x, x ∈ s →
       p A ≤ #(cell t (look A) x) ∧ #(cell t (look A) x) ≤ c * p A) :
    Regular s (c*c*m) := by
  have hlu (A : Set I) : size s A * p A ≤ m * #s :=
    (fiberLower (fun x hx => (bounds A x hx).1)).trans hsize
  have hru (A : Set I) : #s ≤ size s A * (c * p A) := by
    apply (mul_one #s).symm.le.trans
    apply fiberUpper
    intro x hx
    rw [mul_one]
    exact (card_le_card (filter_subset_filter _ ht)).trans (bounds A x hx).2
  intro A B x hx
  have hc : size (cell s (look A) x) B * p (A ∪ B) ≤ c * p A :=
    imageLimit (w:=look (A ∪ B)) t (by
      intro i j he
      exact ⟨look_eq.mpr fun z hz => look_eq.mp he z (.inr hz),
        look_eq.mpr fun z hz => look_eq.mp he z (.inl hz)⟩)
        (fun y hy => (bounds _ y hy).1) x (bounds _ x hx).2
  have h1 := hlu A
  have h2 := hru (A ∪ B)
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (hp A) (hp (A ∪ B)))
  calc
    _ = (size (cell s (look A) x) B * p (A ∪ B)) * (size s A * p A) := by ring
    _ ≤ (c * p A) * (m * (size s (A ∪ B) * (c * p (A ∪ B)))) :=
      Nat.mul_le_mul hc (h1.trans (Nat.mul_le_mul_left _ h2))
    _ = _ := by ring

lemma cell_sub {Ω P : Type} (s : Finset Ω) (f : Ω → P) (x : Ω) : cell s f x ⊆ s :=
  filter_subset ..

lemma getLarge {Ω P : Type} [Fintype P] {t : Finset Ω} (ht : t.Nonempty) (fn : Ω → P) :
    ∃ a ∈ t, #t ≤ Fintype.card P * #(cell t fn a) := by
  obtain ⟨a,ha,h⟩ := fiberLarge t ht fn
  exact ⟨a,ha,h.trans (Nat.mul_le_mul_right _ (card_le_univ _))⟩

lemma regularize [Fintype I] {c m : ℕ} (ht : t.Nonempty)
    (hc : 1 < c) (hsize : #t < c ^ m) :
    ∃ s ⊆ t, s.Nonempty ∧ #t ≤ m ^ Fintype.card (Set I) * #s ∧
      Regular s (c*c*(m ^ Fintype.card (Set I))) := by
  have hm : 0 < m := by
    by_contra! h
    rw [show m = 0 by omega,pow_zero] at hsize
    exact (not_le.mpr hsize) (card_pos.mpr ht)
  let fn (x : I → Q) (A : Set I) : Fin m := ⟨Nat.log c #(cell t (look A) x), by
    exact Nat.log_lt_of_lt_pow' hm.ne' (lt_of_le_of_lt (card_le_card (cell_sub ..)) hsize)⟩
  obtain ⟨a,ha,h⟩ := getLarge ht fn
  let s := cell t fn a
  have hs : #t ≤ m ^ Fintype.card (Set I) * #s := by
    simpa only [Fintype.card_fun,Fintype.card_fin] using h
  refine ⟨s,cell_sub ..,⟨a,cell_iff.mpr ⟨ha,rfl⟩⟩,hs,
    regular_of_buckets (cell_sub ..) hs (fun A => c ^ (fn a A).val)
      (fun _ => pow_pos (by omega) _) ?_⟩
  intro A x hx
  obtain ⟨hxt,hfn⟩ := cell_iff.mp hx
  rw [← hfn]
  have hn := Finset.card_pos.mpr (show (cell t (look A) x).Nonempty from
    ⟨x,cell_iff.mpr ⟨hxt,rfl⟩⟩)
  refine ⟨Nat.pow_log_le_self _ hn.ne',?_⟩
  have hi := Nat.lt_pow_succ_log_self hc #(cell t (look A) x)
  rw [pow_succ,mul_comm] at hi
  exact hi.le

end
end RateCut
