import Threshold.RateCover
import Threshold.RateLimit

/-! Equivalence between the storage formulation and unrestricted zero-error broadcasts. -/

namespace RateCut
open Finset Function
open scoped Classical
noncomputable section

variable {I : Type} [Fintype I] {G : Game I} {r : ℝ}

/-- The infimum normalized message length when encoders and decoders
are arbitrary maps, with the alphabet and output set free to vary. -/
def Broadcast (G : Game I) (r : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ (Q B : Type) (_ : Fintype Q) (_ : Fintype B)
    (F : (I → Q) → B), 1 < Fintype.card Q ∧ Valid G F ∧
    vol (Fintype.card Q) (Fintype.card B) ≤ r + ε

theorem Broadcast.possible (p : Broadcast G r) : Possible G r := by
  intro ε he
  obtain ⟨Q,B,fq,fb,F,hq,hf,hv⟩ := p ε he
  let _ : Nonempty Q := Fintype.card_pos_iff.mp (lt_trans Nat.one_pos hq)
  obtain ⟨x,hx,h⟩ := getLarge (univ_nonempty (α:=I → Q)) F
  let s := cell univ F x
  have hn : s.Nonempty := ⟨x,cell_iff.mpr ⟨hx,rfl⟩⟩
  refine ⟨Q,fq,s,hq,hn,?_,?_⟩
  · intro i J hi hg y hy z hz
    exact hf _ _ hi hg y z ((cell_iff.mp hy).2.trans (cell_iff.mp hz).2.symm)
  have hb : 0 < Fintype.card B := Fintype.card_pos_iff.mpr ⟨F x⟩
  rw [card_univ,Fintype.card_fun] at h
  have hu := vol_mono (q:=Fintype.card Q) (pow_pos (lt_trans Nat.one_pos hq) _) h
  rw [vol_prod _ hb (card_pos.mpr hn),vol_pow,vol_self hq] at hu
  linarith

lemma coverLog {n m q k s : ℕ} (hm : 0 < m) (hq : 1 < q) (hk : 0 < k)
    (hs : 0 < s) (hb : k*s ≤ 2*(q^m)^n*q^3) :
    vol (q^m) k + vol (q^m) s ≤ n + 4/(m:ℝ) := by
  have hq' : 0 < q := by omega
  have hb' : k*s ≤ (q^m)^n*q^4 := by
    calc
      _ ≤ q*(q^m)^n*q^3 := hb.trans
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hq))
      _ = _ := by ring
  have h := vol_mono (q:=q^m) (Nat.mul_pos hk hs) hb'
  rw [vol_prod _ hk hs,vol_prod _ (by positivity) (by positivity),vol_pow,
    vol_self (Nat.one_lt_pow hm.ne' hq),vol_scale_pow hq hm] at h
  simpa only [Nat.cast_ofNat,mul_one] using h

lemma words_bound {n m q : ℕ} (hm : m < q) (hn : n < q) :
    (q^m)^n < 2^(q^3) := by
  rw [← pow_mul]
  have he : q^(m*n) ≤ (2^q)^(m*n) := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
  rw [← pow_mul] at he
  apply he.trans_lt
  apply Nat.pow_lt_pow_right (by decide)
  rw [pow_succ,pow_two,mul_comm (q*q)]
  exact Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt hm hn) (by omega)

lemma relabel_size {O X Y : Type} (v : X ≃ Y) (s : Finset (O → X)) :
    #(s.image fun x => v ∘ x) = #s :=
  card_image_of_injective _ fun _ _ h => funext fun i => v.injective (congrFun h i)

lemma Possible.send (p : Possible G r) (ε : ℝ) (he : 0 < ε) (K : ℕ) :
    ∃ (q k : ℕ) (_ : NeZero q) (F : (I → ZMod q) → Fin k),
     1 < q ∧ K < q ∧ 0 < k ∧ Valid G F ∧ vol q k ≤ r + ε := by
  obtain ⟨m,hm⟩ := exists_nat_gt (6/ε)
  have hm' : 0 < m := by exact_mod_cast (show (0:ℝ) < m from (by positivity : (0:ℝ) < 6/ε).trans hm)
  obtain ⟨s⟩ := p.sample (m+Fintype.card I+K) (by omega)
  let d := m+Fintype.card I+K
  have hd : 0 < d := by dsimp [d]; omega
  let q := Fintype.card s.Q
  have hq : 1 < q := s.big
  have hq' : d < q := s.many
  have hm0 : Fintype.card I < q := by dsimp [d] at hq'; omega
  have ht : 1 < q^d := Nat.one_lt_pow hd.ne' hq
  let _ : NeZero (q^d) := ⟨by omega⟩
  let v : (Fin d → s.Q) ≃ ZMod (q^d) :=
    Fintype.equivOfCardEq (by rw [ZMod.card,Fintype.card_fun,Fintype.card_fin])
  have hx : Fintype.card (ZMod (q^d)) ^ Fintype.card I < 2^(q^3) := by
    rw [ZMod.card]; exact words_bound hq' hm0
  obtain ⟨k,F,hF,hk,hb⟩ :=
    (s.ok.relabel v).cover (by rw [← card_pos,relabel_size]; exact card_pos.mpr s.ne) hx
  rw [relabel_size,ZMod.card] at hb
  refine ⟨q^d,k,inferInstance,F,ht,?_,hk,hF,?_⟩
  · have hh : K < q := by dsimp [d] at hq'; omega
    exact hh.trans_le (Nat.le_self_pow hd.ne' _)
  have h1 := coverLog hd hq hk (card_pos.mpr s.ne) hb
  have h2 : (Fintype.card I:ℝ) - r ≤ vol (q^d) #s.words + 2 / (d:ℝ) := s.dense
  have h3 : 6 / (d:ℝ) < ε := by
    have hh : (m:ℝ) ≤ d := by exact_mod_cast (show m ≤ d by dsimp [d]; omega)
    apply (div_lt_iff₀ (by positivity : 0 < (d:ℝ))).mpr
    rw [mul_comm]
    exact (div_lt_iff₀ he).mp (hm.trans_le hh)
  rw [show 6 / (d:ℝ) = 4 / d + 2 / d by ring] at h3
  linarith

theorem Possible.broadcast (p : Possible G r) : Broadcast G r := by
  intro ε he
  obtain ⟨q,k,hq,F,h1,_,_,hF,hv⟩ := p.send ε he 0
  exact ⟨ZMod q,Fin k,inferInstance,inferInstance,F,by simpa [ZMod.card] using h1,hF,
    by simpa [ZMod.card] using hv⟩

theorem broadcast_iff : Broadcast G r ↔ Possible G r :=
  ⟨Broadcast.possible,Possible.broadcast⟩

end
end RateCut
