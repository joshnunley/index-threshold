import Threshold.FieldComparison

/-! Fits with integer entries. A modulus zero means equality of integers. Diagonal blocks are
    one common scalar, and rational fits are scaled to clear denominators. -/

namespace RateCut.Cert.Solid
open Frames3 Fields
open scoped Classical
noncomputable section
variable {G : Graph} {p c l k : ℕ}

/-- Block fit of dimension l and width k over the integers modulo p with diagonal c. -/
def Fit (G : Graph) (p c l k : ℕ) : Prop :=
  ∃ (C : G.D → Matrix (Fin l) (Fin k) (ZMod p)) (R : G.D → Matrix (Fin k) (Fin l) (ZMod p)),
    (∀ i, R i * C i = (c : ZMod p) • (1 : Matrix (Fin k) (Fin k) (ZMod p))) ∧
      ∀ i j, j ∈ G.miss i → R i * C j = 0

lemma scalar_map {R T : Type} [CommRing R] [CommRing T] {I : Type} [Fintype I] [DecidableEq I]
    (f : R →+* T) (a : R) :
    ((a • (1 : Matrix I I R)).map f) = f a • (1 : Matrix I I T) := by
  ext i j
  by_cases h : i = j <;> simp [h]

theorem to_field {K : Type} [Field K] (f : ZMod p →+* K) (hc : (c:K) ≠ 0)
    (h : Fit G p c l k) : Nonempty (Fitting G (Fin l) (Fin k) K) := by
  obtain ⟨C,R,h1,h0⟩ := h
  refine ⟨⟨fun i => (C i).map f,fun i => (R i).map f,?_,?_⟩⟩
  · intro i
    rw [← Matrix.map_mul,h1,scalar_map,map_natCast,Matrix.det_smul,Matrix.det_one,mul_one]
    exact (isUnit_iff_ne_zero.mpr hc).pow _
  intro i j hj
  rw [← Matrix.map_mul,h0 i j hj]
  exact Matrix.map_zero f (map_zero f)

variable {N I : Type} [Fintype N] [Fintype I] [DecidableEq I]

lemma relabel {R : Type} [CommRing R] (a : R) (C : G.D → Matrix N I R) (D : G.D → Matrix I N R)
    (h1 : ∀ i, D i * C i = a • (1 : Matrix I I R)) (h0 : ∀ i j, j ∈ G.miss i → D i * C j = 0) :
    ∃ (C' : G.D → Matrix (Fin (Fintype.card N)) (Fin (Fintype.card I)) R)
      (D' : G.D → Matrix (Fin (Fintype.card I)) (Fin (Fintype.card N)) R),
      (∀ i, D' i * C' i = a • (1 : Matrix (Fin (Fintype.card I)) (Fin (Fintype.card I)) R)) ∧
        ∀ i j, j ∈ G.miss i → D' i * C' j = 0 := by
  let e := Fintype.equivFin N
  let g := Fintype.equivFin I
  refine ⟨fun i => (C i).submatrix e.symm g.symm,fun i => (D i).submatrix g.symm e.symm,?_,?_⟩
  · intro i
    rw [Matrix.submatrix_mul_equiv,h1]
    ext s t
    simp [Matrix.one_apply]
  intro i j hj
  rw [Matrix.submatrix_mul_equiv,h0 i j hj]
  rfl

theorem of_prime [Fact p.Prime] (A : Fitting G N I (ZMod p)) :
    Fit G p 1 (Fintype.card N) (Fintype.card I) := by
  let E := Normal.ofFit A
  exact relabel _ E.col E.row (fun i => by rw [E.self,Nat.cast_one,one_smul]) E.zero

lemma clear {X : Type} [Fintype X] (f : X → ℚ) :
    ∃ d : ℕ, d ≠ 0 ∧ ∃ z : X → ℤ, ∀ x, (z x : ℚ) = d * f x := by
  refine ⟨∏ x, (f x).den,Finset.prod_ne_zero_iff.mpr fun x _ => (f x).den_ne_zero,
    fun x => (∏ y ∈ Finset.univ.erase x, ((f y).den:ℤ)) * (f x).num,?_⟩
  intro x
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ x)]
  push_cast
  have h : ((f x).den:ℚ) * f x = (f x).num := Rat.den_mul_eq_num (f x)
  linear_combination (-(∏ y ∈ Finset.univ.erase x, ((f y).den:ℚ))) * h

theorem of_rational (A : Fitting G N I ℚ) :
    ∃ c : ℕ, c ≠ 0 ∧ Fit G 0 c (Fintype.card N) (Fintype.card I) := by
  let E := Normal.ofFit A
  obtain ⟨a,ha,x,hx⟩ := clear fun t : G.D × N × I => E.col t.1 t.2.1 t.2.2
  obtain ⟨b,hb,y,hy⟩ := clear fun t : G.D × I × N => E.row t.1 t.2.1 t.2.2
  let C (i : G.D) : Matrix N I ℤ := fun s t => x (i,s,t)
  let D (i : G.D) : Matrix I N ℤ := fun s t => y (i,s,t)
  have hi : Function.Injective (fun M : Matrix I I ℤ => M.map (Int.castRingHom ℚ)) :=
    Matrix.map_injective Int.cast_injective
  have hm (i j) : (D i * C j).map (Int.castRingHom ℚ) = ((b*a:ℕ):ℚ) • (E.row i * E.col j) := by
    have h1 : (C j).map (Int.castRingHom ℚ) = (a:ℚ) • E.col j := by
      ext s t
      exact hx (j,s,t)
    have h2 : (D i).map (Int.castRingHom ℚ) = (b:ℚ) • E.row i := by
      ext s t
      exact hy (i,s,t)
    rw [Matrix.map_mul,h1,h2,Matrix.smul_mul,Matrix.mul_smul,smul_smul,Nat.cast_mul]
  have h1 (i) : D i * C i = ((b*a:ℕ):ℤ) • (1 : Matrix I I ℤ) := by
    apply hi
    dsimp only
    rw [hm,E.self,scalar_map,map_natCast]
  have h0 (i j) (hj : j ∈ G.miss i) : D i * C j = 0 := by
    apply hi
    dsimp only
    rw [hm,E.zero i j hj,smul_zero]
    exact (Matrix.map_zero _ (map_zero _)).symm
  obtain ⟨C',D',h1',h0'⟩ := relabel _ C D h1 h0
  let f := Int.castRingHom (ZMod 0)
  refine ⟨b*a,Nat.mul_ne_zero hb ha,fun i => (C' i).map f,fun i => (D' i).map f,?_,?_⟩
  · intro i
    rw [← Matrix.map_mul,h1',scalar_map,map_natCast]
  intro i j hj
  rw [← Matrix.map_mul,h0' i j hj]
  exact Matrix.map_zero f (map_zero f)

/-- Some fit has normalized dimension below m/(b+1). -/
def Reach (G : Graph) (p m b : ℕ) : Prop :=
  ∃ c l k : ℕ, 0 < k ∧ l*(b+1) < m*k ∧ (c = 1 ∨ (p = 0 ∧ c ≠ 0)) ∧ Fit G p c l k

lemma ratio {m b l k : ℕ} (hk : 0 < k) :
    (l:ℝ)/k < (m:ℝ)/((b+1:ℕ):ℝ) ↔ l*(b+1) < m*k := by
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  norm_cast

omit [DecidableEq I] in
lemma small {m b : ℕ} {s : ℝ} (hs : s < (m:ℝ)/((b+1:ℕ):ℝ)) (hi : 0 < Fintype.card I)
    (hn : (Fintype.card N:ℝ) ≤ (s+((m:ℝ)/((b+1:ℕ):ℝ)-s)/2)*Fintype.card I) :
    Fintype.card N*(b+1) < m*Fintype.card I := by
  apply (ratio hi).mp
  have hi' : (0:ℝ) < Fintype.card I := by exact_mod_cast hi
  rw [div_lt_iff₀ hi']
  apply hn.trans_lt
  apply mul_lt_mul_of_pos_right _ hi'
  linarith

theorem fixed (K : Type) [Field K] (p : ℕ) [CharP K p] (m b : ℕ) :
    (∃ s < (m:ℝ)/((b+1:ℕ):ℝ), LinearAt G K s) ↔ Reach G p m b := by
  constructor
  · rintro ⟨s,hs,h⟩
    have he : 0 < ((m:ℝ)/((b+1:ℕ):ℝ)-s)/2 := by linarith
    rcases CharP.char_is_prime_or_zero K p with hp|hz
    · have : Fact p.Prime := ⟨hp⟩
      let _ := ZMod.algebra K p
      obtain ⟨N,I,fn,fi,di,hi,hn,⟨A⟩⟩ := lin_down (K:=ZMod p) h _ he
      exact ⟨1,_,_,hi,small hs hi hn,.inl rfl,of_prime A⟩
    subst p
    let _ := CharP.charP_to_charZero K
    obtain ⟨N,I,fn,fi,di,hi,hn,⟨A⟩⟩ := lin_down (K:=ℚ) h _ he
    obtain ⟨c,hc,hf⟩ := of_rational A
    exact ⟨c,_,_,hi,small hs hi hn,.inr ⟨rfl,hc⟩,hf⟩
  rintro ⟨c,l,k,hk,hl,hc,hf⟩
  have hc' : (c:K) ≠ 0 := by
    rcases hc with rfl|⟨rfl,hc⟩
    · simp
    let _ := CharP.charP_to_charZero K
    exact Nat.cast_ne_zero.mpr hc
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  refine ⟨(l:ℝ)/k,(ratio hk).mpr hl,?_⟩
  intro ε he
  refine ⟨Fin l,Fin k,inferInstance,inferInstance,inferInstance,by simpa using hk,?_,
    to_field (ZMod.castHom dvd_rfl K) hc' hf⟩
  rw [Fintype.card_fin,Fintype.card_fin,add_mul,div_mul_cancel₀ _ hk'.ne']
  have : 0 < ε*k := by positivity
  linarith

/-- No primality test is needed. A modulus at least two has a prime factor. -/
theorem linear (m b : ℕ) :
    (∃ s < (m:ℝ)/((b+1:ℕ):ℝ), AnyAt G s) ↔
      ∃ p l k : ℕ, 2 ≤ p ∧ 0 < k ∧ l*(b+1) < m*k ∧ Fit G p 1 l k := by
  constructor
  · rintro ⟨s,hs,h⟩
    have he : 0 < ((m:ℝ)/((b+1:ℕ):ℝ)-s)/2 := by linarith
    obtain ⟨p,hp,N,I,fn,fi,di,hi,hn,⟨A⟩⟩ := any_iff_prime.mp h _ he
    exact ⟨p,_,_,hp.out.two_le,hi,small hs hi hn,of_prime A⟩
  rintro ⟨p,l,k,hp,hk,hl,hf⟩
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have : Fact p.minFac.Prime := ⟨Nat.minFac_prime (by omega)⟩
  refine ⟨(l:ℝ)/k,(ratio hk).mpr hl,?_⟩
  intro ε he
  refine ⟨ZMod p.minFac,inferInstance,Fin l,Fin k,inferInstance,inferInstance,inferInstance,
    by simpa using hk,?_,to_field (ZMod.castHom p.minFac_dvd _) (by simp) hf⟩
  rw [Fintype.card_fin,Fintype.card_fin,add_mul,div_mul_cancel₀ _ hk'.ne']
  have : 0 < ε*k := by positivity
  linarith

end
end RateCut.Cert.Solid
