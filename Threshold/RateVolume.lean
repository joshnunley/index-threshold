import Threshold.RateRegular

/-! Normalized logarithms of finite projections. -/

namespace RateCut
open Finset Function
open scoped Classical
noncomputable section

/-- Logarithmic size measured in letters of an arbitrary alphabet. -/
def vol (q n : ℕ) : ℝ := Real.log (n:ℝ) / Real.log (q:ℝ)

lemma vol_mono {q m n : ℕ} (hm : 0 < m) (h : m ≤ n) : vol q m ≤ vol q n := by
  by_cases hq : q = 0
  · simp [vol,hq]
  apply div_le_div_of_nonneg_right (Real.log_le_log (by positivity) (by exact_mod_cast h))
  exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hq)

lemma vol_le_vol {q m n : ℕ} (hq : 1 < q) (hm : 0 < m) (hn : 0 < n) :
    vol q m ≤ vol q n ↔ m ≤ n := by
  have h : 0 < Real.log (q : ℝ) := Real.log_pos (by exact_mod_cast hq)
  unfold vol
  rw [div_le_div_iff_of_pos_right h,Real.log_le_log_iff (by positivity) (by positivity)]
  norm_cast

lemma vol_nonneg (q n : ℕ) : 0 ≤ vol q n := by
  by_cases hn : n = 0
  · simp [vol,hn]
  simpa [vol] using vol_mono (q:=q) (m:=1) (n:=n) (by decide) (Nat.one_le_iff_ne_zero.mpr hn)

@[simp] lemma vol_one (q : ℕ) : vol q 1 = 0 := by simp [vol]
lemma vol_self {q : ℕ} (h : 1 < q) : vol q q = 1 :=
  div_self (Real.log_pos (show (1:ℝ) < q by exact_mod_cast h)).ne'

lemma vol_prod (q : ℕ) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    vol q (m * n) = vol q m + vol q n := by
  simp [vol,Real.log_mul (show (m:ℝ) ≠ 0 by positivity) (show (n:ℝ) ≠ 0 by positivity),add_div]

lemma vol_pow (q n k : ℕ) : vol q (n ^ k) = k * vol q n := by
  simp [vol,Real.log_pow,mul_div_assoc]

lemma vol_scale (q m n : ℕ) (hm : 0 < m) :
    vol (q^m) n * m = vol q n := by
  unfold vol
  rw [Nat.cast_pow,Real.log_pow]
  by_cases he : Real.log (q:ℝ) = 0
  · simp [he]
  field_simp

lemma vol_scale_pow {q m : ℕ} (hq : 1 < q) (hm : 0 < m) (n : ℕ) :
    vol (q^m) (q^n) = n / (m:ℝ) := by
  apply (eq_div_iff (by positivity : (m:ℝ) ≠ 0)).mpr
  rw [vol_scale _ _ _ hm,vol_pow,vol_self hq,mul_one]

variable {I Q : Type} [Fintype Q]

def H (s : Finset (I → Q)) (A : Set I) := vol (Fintype.card Q) (size s A)

variable {s : Finset (I → Q)} {A B : Set I}
lemma H_nonneg (s : Finset (I → Q)) (A : Set I) : 0 ≤ H s A := vol_nonneg ..

lemma H_mono (hs : s.Nonempty) (h : A ⊆ B) : H s A ≤ H s B :=
  vol_mono (size_pos hs _) (size_mono s h)

@[simp] lemma H_all (s : Finset (I → Q)) :
    H s Set.univ = vol (Fintype.card Q) #s := by simp [H]
lemma H_empty (hs : s.Nonempty) : H s ∅ = 0 := by simp [H,size_empty hs]

lemma H_insert (hs : s.Nonempty) (hq : 1 < Fintype.card Q) (A : Set I) (i : I) :
    H s (insert i A) ≤ H s A + 1 := by
  have h := vol_mono (q:=Fintype.card Q) (size_pos hs _) (size_insert s i A)
  rw [vol_prod _ (size_pos hs _) (by omega),vol_self hq] at h
  exact h

lemma H_bound [Fintype I] (hs : s.Nonempty) (hq : 1 < Fintype.card Q) (A : Set I) :
    H s A ≤ Fintype.card I := by
  apply (H_mono hs (Set.subset_univ A)).trans
  rw [H_all]
  have h := vol_mono (q:=Fintype.card Q) (card_pos.mpr hs) (card_le_univ s)
  rw [Fintype.card_fun,vol_pow,vol_self hq,mul_one] at h
  exact h

lemma H_sub {r : ℕ} (hr : 0 < r) (hs : s.Nonempty) (reg : Regular s r) (A B : Set I) :
    H s (A ∪ B) + H s (A ∩ B) ≤ H s A + (vol (Fintype.card Q) r + H s B) := by
  have h := vol_mono (q:=Fintype.card Q) (Nat.mul_pos (size_pos hs _) (size_pos hs _))
    (reg.sub A B)
  rw [vol_prod _ (size_pos hs _) (size_pos hs _),vol_prod _ (size_pos hs _)
    (Nat.mul_pos hr (size_pos hs _)),vol_prod _ hr (size_pos hs _)] at h
  exact h

lemma H_list {r : ℕ} (hr : 0 < r) (hs : s.Nonempty) (reg : Regular s r)
    (A B : Set I) {x : I → Q} (hx : x ∈ s) :
    vol (Fintype.card Q) (size (cell s (look A) x) B) + H s A ≤
      vol (Fintype.card Q) r + H s (A ∪ B) := by
  have hc : (cell s (look A) x).Nonempty := ⟨x,cell_iff.mpr ⟨hx,rfl⟩⟩
  have h := vol_mono (q:=Fintype.card Q) (Nat.mul_pos (size_pos hc _) (size_pos hs _))
    (reg A B x hx)
  rw [vol_prod _ (size_pos hc _) (size_pos hs _),vol_prod _ hr (size_pos hs _)] at h
  exact h

lemma H_fiber (hs : s.Nonempty) (A B : Set I) :
    ∃ x ∈ s, H s (A ∪ B) ≤ H s A + vol (Fintype.card Q) (size (cell s (look A) x) B) := by
  obtain ⟨x,hx,hmax⟩ := Finset.exists_max_image s (fun y => size (cell s (look A) y) B) hs
  have hb : size s (A ∪ B) * 1 ≤ size s A * size (cell s (look A) x) B := by
    apply imageFibers (v:=look B)
    · intro x _ y _ he hf
      apply look_eq.mpr
      rintro i (hi|hi)
      · exact look_eq.mp he i hi
      exact look_eq.mp hf i hi
    intro y hy
    rw [mul_one]
    exact hmax y hy
  rw [mul_one] at hb
  have hc : (cell s (look A) x).Nonempty := ⟨x,cell_iff.mpr ⟨hx,rfl⟩⟩
  have h := vol_mono (q:=Fintype.card Q) (size_pos hs _) hb
  rw [vol_prod _ (size_pos hs _) (size_pos hc _)] at h
  exact ⟨x,hx,h⟩

end
end RateCut
