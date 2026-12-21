import Threshold.RateAlphabet
import Threshold.RateRatio

/-! Converting a family with small uncertainty lists to an exact storage witness. -/

namespace RateCut
open Finset Function
open scoped Classical
noncomputable section

variable {q m z y : ℕ} {δ e : ℝ}

lemma cut_size (hq : 1 < q) (hm : 0 < m)
    (hs : 3 / (m:ℝ) < δ) {a : ℕ} (ha : 0 < a) (ha' : a ≤ q) :
    vol (q^m) a < δ := by
  have h := vol_mono (q:=q^m) ha ha'
  have ht : vol (q^m) q = 1 / (m:ℝ) := by simpa using vol_scale_pow hq hm 1
  rw [ht] at h
  exact lt_of_le_of_lt (h.trans (div_le_div_of_nonneg_right (by norm_num) (by positivity))) hs

lemma vol_compl (hq : 1 < q) (hm : 0 < m) (hy : 1 < y) (hz : 0 < z)
    (hp : y*z=q^m) :
    vol (q^m) z = 1 - vol (q^m) y := by
  have : vol (q^m) y + vol (q^m) z = 1 := by
    rw [← vol_prod _ (by omega) hz,hp,vol_self (Nat.one_lt_pow hm.ne' hq)]
  linarith

lemma cut_list (hq : 1 < q) (hm : 0 < m) (hs : 3 / (m:ℝ) < δ)
    (hy : 1 < y) (hz : 0 < z) (hp : y*z=q^m) (hv : vol (q^m) y ≤ e - 5 * δ)
    {n v : ℕ} (hn : 0 < n) (hc : n ≤ q) (hv' : 0 < v)
    (hl : vol (q^m) v ≤ 1 - e + 3*δ) :
    n * v ≤ z := by
  apply (vol_le_vol (Nat.one_lt_pow hm.ne' hq) (Nat.mul_pos hn hv') hz).mp
  rw [vol_prod _ hn hv',vol_compl hq hm hy hz hp]
  linarith [cut_size hq hm hs hn hc,vol_nonneg (q^m) n]

lemma cut_bound (hq : 1 < q) (hm : 0 < m) (hs : 3 / (m:ℝ) < δ)
    (hy : 1 < y) (hz : 0 < z) (hp : y*z=q^m) {t v n : ℕ} (ht : 0 < t)
    (hv : 0 < v) (hle : v ≤ (2*z)^n*t) :
    vol (q^m) v ≤ n * (δ + (1-vol (q^m) y)) + vol (q^m) y * vol y t := by
  have hu := vol_mono (q:=q^m) hv hle
  rw [vol_prod _ (by positivity) ht,vol_pow,vol_prod _ (by decide) hz,
    vol_compl hq hm hy hz hp] at hu
  rw [vol_chain _ _ _ hy]
  exact hu.trans (by gcongr; exact (cut_size hq hm hs (show 0<2 by decide) hq).le)

variable {I Q : Type} [Fintype I] [Fintype Q] {G : Game I}

lemma trim {k ε : ℝ} (hk : 0 ≤ k) (he : 0 < e) (he' : e ≤ 1) (hε : 0 < ε)
    (hd : 12*δ < e)
    (hb : δ * (6*k + Fintype.card I + 2) ≤ ε*e/2)
    (hq : 1 < q) (hm : 0 < m) (hs : 3 / (m:ℝ) < δ)
    (hQ : Fintype.card Q = q^m) (hI : 2 * Fintype.card (Set I) ≤ q)
    (s : Finset (I → Q)) (hn : s.Nonempty)
    (large : (Fintype.card I:ℝ) - e*k ≤ vol (q^m) #s + 2*δ)
    (lists : ∀ x ∈ s, ∀ i J, i ∉ J → G i J →
      0 < #(opts s i J x) ∧ vol (q^m) #(opts s i J x) ≤ 1-e + 3*δ) :
    ∃ (Y : Type) (_ : Fintype Y) (t : Finset (I → Y)),
      1 < Fintype.card Y ∧ t.Nonempty ∧ Store G t ∧
      (Fintype.card I:ℝ) - k ≤ vol (Fintype.card Y) #t + ε := by
  obtain ⟨y,z,hy,hz,hp,hlo,hhi⟩ := ratio_split hq hm he' (by linarith) hs
  let v : Q ≃ Fin y × Fin z := Fintype.equivOfCardEq (by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,hp,hQ])
  let nz : NeZero z := ⟨hz.ne'⟩
  obtain ⟨t,ht,hts⟩ := alphabet (G:=G) v s (by
    intro x hx i J hi hg
    obtain ⟨h1,h2⟩ := lists x hx i J hi hg
    rw [Fintype.card_fin]
    exact cut_list hq hm hs hy hz hp hhi (by exact Nat.mul_pos (by decide) Fintype.card_pos)
      hI h1 h2)
  rw [Fintype.card_fin] at hts
  have hv := card_pos.mpr hn
  have ht' : 0 < #t := Nat.pos_of_ne_zero (by intro h; rw [h,mul_zero] at hts; omega)
  refine ⟨Fin y,inferInstance,t,by simpa using hy,card_pos.mp ht',ht,?_⟩
  rw [Fintype.card_fin]
  apply budget hk he hε hd hb hlo
  linarith [cut_bound hq hm hs hy hz hp ht' hv hts]

end
end RateCut
