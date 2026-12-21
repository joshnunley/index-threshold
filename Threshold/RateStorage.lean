import Threshold.RateVolume

/-! Storage families, repetitions and limiting rates. -/

namespace RateCut
open Finset Function
open scoped Classical
noncomputable section

/-- At request (i,J), i is wanted, and J is missing besides i.
A request listing i in J is ignored. -/
abbrev Game (I : Type) := I → Set I → Prop

variable {I Q : Type} {G : Game I} {s : Finset (I → Q)}

def Store (G : Game I) (s : Finset (I → Q)) :=
  ∀ i J, i ∉ J → G i J → ∀ x ∈ s, ∀ y ∈ s,
    look (insert i J)ᶜ x = look (insert i J)ᶜ y → x i = y i

lemma Store.sub (hs : Store G s) {t : Finset (I → Q)} (ht : t ⊆ s) :
    Store G t :=
  fun i J h g x hx y hy => hs i J h g x (ht hx) y (ht hy)

lemma Store.vol_eq [Fintype Q] (hs : Store G s) (hn : s.Nonempty)
    {i : I} {J : Set I} (hi : i ∉ J) (hg : G i J) :
    H s (insert i J)ᶜ = H s Jᶜ := by
  refine le_antisymm (H_mono hn (Set.compl_subset_compl.mpr (Set.subset_insert ..))) ?_
  apply vol_mono (size_pos hn _)
  apply imageOrder
  intro x hx y hy h
  apply look_eq.mpr
  intro j hj
  by_cases he : j = i
  · subst j; exact hs i J hi hg x hx y hy h
  exact look_eq.mp h j (by simpa only [Set.mem_compl_iff,Set.mem_insert_iff,he,false_or] using hj)

def rep (n : ℕ) (x : Fin n → (I → Q)) : I → Fin n → Q := fun i j => x j i

def copies (s : Finset (I → Q)) (n : ℕ) : Finset (I → Fin n → Q) :=
  univ.image (fun g : Fin n → ↥s => rep n fun j => (g j).val)

lemma size_copies (s : Finset (I → Q)) (n : ℕ) : #(copies s n) = (#s)^n := by
  unfold copies
  rw [card_image_of_injective]
  · simp
  intro x y e
  ext j i
  exact congrFun (congrFun e i) j

lemma Store.copies (hs : Store G s) (n : ℕ) : Store G (RateCut.copies s n) := by
  intro i J hi hg x hx y hy e
  obtain ⟨x,_,rfl⟩ := mem_image.mp hx
  obtain ⟨y,_,rfl⟩ := mem_image.mp hy
  ext j
  exact hs i J hi hg _ (x j).property _ (y j).property (look_eq.mpr fun k hk =>
    congrFun (look_eq.mp e k hk) j)

variable [Fintype I]

/-- Infimum rate at most r in storage form, without assuming attainment. -/
def Possible (G : Game I) (r : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ (Q : Type) (_ : Fintype Q) (s : Finset (I → Q)),
    1 < Fintype.card Q ∧ s.Nonempty ∧ Store G s ∧
    (Fintype.card I : ℝ) - r ≤ vol (Fintype.card Q) #s + ε

lemma Possible.large {r} (h : Possible G r) (ε : ℝ) (he : 0 < ε) (n : ℕ) (hn : 0 < n) :
    ∃ (Q : Type) (_ : Fintype Q) (s : Finset (I → Q)),
    n < Fintype.card Q ∧ s.Nonempty ∧ Store G s ∧
    (Fintype.card I : ℝ) - r ≤ vol (Fintype.card Q) #s + ε := by
  obtain ⟨Q,_,s,hq,hs,hg,hv⟩ := h ε he
  refine ⟨Fin n → Q,inferInstance,copies s n,?_,?_,hg.copies n,?_⟩
  · rw [Fintype.card_fun,Fintype.card_fin]
    exact lt_of_lt_of_le (Nat.lt_two_pow_self) (Nat.pow_le_pow_left hq _)
  · apply card_pos.mp
    rw [size_copies]
    exact pow_pos (card_pos.mpr hs) _
  rw [size_copies,Fintype.card_fun,Fintype.card_fin,vol_pow,mul_comm,vol_scale _ _ _ hn]
  exact hv

/-- The regular family uses m coordinates over an auxiliary alphabet of size q. -/
structure Sample (G : Game I) (r : ℝ) (m : ℕ) where
  Q : Type
  fin : Fintype Q
  big : 1 < Fintype.card Q
  many : m < Fintype.card Q
  words : Finset (I → Fin m → Q)
  ne : words.Nonempty
  ok : Store G words
  reg : Regular words ((Fintype.card Q)^3)
  dense : (Fintype.card I : ℝ) - r ≤ vol (Fintype.card Q ^ m) #words + 2 / (m:ℝ)

attribute [instance] Sample.fin

lemma Possible.sample {r} (h : Possible G r) (m : ℕ) (hm : 0 < m) :
    Nonempty (Sample G r m) := by
  let p := m * Fintype.card I + 1
  let M := p ^ Fintype.card (Set I)
  obtain ⟨Q,fin,S,hq,hS,hg,hv⟩ := h.large (1 / m) (by positivity) (m+M+1) (by omega)
  let q := Fintype.card Q
  change m+M+1 < q at hq
  have hq1 : 1 < q := by omega
  have hq0 : 0 < q := by omega
  have hM : M ≤ q := by omega
  have hT : (copies S m).Nonempty := card_pos.mp (by
    rw [size_copies]
    exact pow_pos (card_pos.mpr hS) _)
  have hp : #(copies S m) < q ^ p := by
    apply lt_of_le_of_lt (card_le_univ _)
    rw [Fintype.card_fun,Fintype.card_fun,Fintype.card_fin,← pow_mul]
    exact Nat.pow_lt_pow_right hq1 (Nat.lt_succ_self _)
  obtain ⟨s,hsub,hn,hl,he⟩ := regularize hT hq1 hp
  refine ⟨Q,fin,hq1,by exact (show m < q by omega),s,hn,(hg.copies m).sub hsub,?_,?_⟩
  · intro A B x hx
    apply (he A B x hx).trans
    rw [pow_succ,pow_two]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hM)
  have hu : #(copies S m) ≤ q * #s :=
    hl.trans (Nat.mul_le_mul_right _ hM)
  have hb := vol_mono (q:=q^m) (Finset.card_pos.mpr hT) hu
  rw [size_copies,vol_pow,mul_comm,vol_scale _ _ _ hm,
      vol_prod _ hq0 (card_pos.mpr hn)] at hb
  have ht : vol (q^m) q = 1 / (m:ℝ) := by
    simpa using vol_scale_pow hq1 hm 1
  rw [ht] at hb
  change (Fintype.card I : ℝ) - r ≤ vol (q^m) #s + 2 / (m:ℝ)
  change (Fintype.card I : ℝ) - r ≤ vol q #S + 1 / (m:ℝ) at hv
  rw [show 2 / (m:ℝ) = 1/m + 1/m by ring]
  linarith

end
end RateCut
