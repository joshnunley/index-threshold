import LP.Low
import Edge.Three

/-! Clique recognition from ordinary matrix codes. -/
namespace RateCut.Cert
open Primrec
open scoped Classical

def weight (b : Bits) : ℕ := (b.map (fun t => bif t then 1 else 0)).sum

lemma weight_primitive : Primrec weight := by
  have h : Primrec (fun b : Bits => b.map (fun t => bif t then (1:ℕ) else 0)) :=
    list_map Primrec.id (show Primrec₂ (fun _ : Bits => fun t => bif t then (1:ℕ) else 0)
      from Primrec.cond snd (const 1) (const 0))
  have step := list_foldr h (const 0)
    (show Primrec₂ (fun _ : Bits => fun p : ℕ × ℕ => p.1+p.2)
      from nat_add.comp (fst.comp snd) (snd.comp snd))
  apply step.of_eq
  intro b
  exact List.sum_eq_foldr.symm

lemma weight_bits {G : Graph} {n : ℕ} (e : G.D ≃ Fin n) (A) :
    weight (bits e A) = A.ncard := by
  rw [weight,bits,List.map_ofFn,List.sum_ofFn]
  have he : (∑ i : G.D, if i ∈ A then 1 else (0:ℕ)) = A.ncard := by
    rw [Finset.sum_boole,Set.ncard_eq_toFinset_card]
    simp
  rw [← he]
  apply Fintype.sum_equiv e.symm
  intro i
  by_cases h : e.symm i ∈ A <;> simp [h]

def complete (p : MatrixCode) (b : Bits) :=
  ∀ i ∈ List.range p.1, marked b i →
    ∀ j ∈ List.range p.1, marked b j → j ≠ i → edgeAt p i j

def clique (k : ℕ) (p : MatrixCode) :=
  ∃ b ∈ enumerate p.1, weight b = k ∧ complete p b

theorem complete_pred : PrimrecRel complete := by
  let good (x : (MatrixCode × Bits) × ℕ) (j : ℕ) :=
    marked x.1.2 j → j ≠ x.2 → edgeAt x.1.1 x.2 j
  have h : PrimrecRel good :=
    implies (mark_pred (snd.comp (fst.comp fst)) snd)
      (implies (Primrec.eq.comp snd (snd.comp fst)).not
        (edge_pred (fst.comp (fst.comp fst)) (snd.comp fst) snd))
  let P (x : MatrixCode × Bits) (i : ℕ) :=
    marked x.2 i → ∀ j ∈ List.range x.1.1, good (x,i) j
  exact universal (p:=P) (list_range.comp (fst.comp fst))
    (implies (mark_pred (snd.comp fst) snd)
      (universal (p:=good) (list_range.comp (fst.comp (fst.comp fst))) h))

theorem clique_pred (k : ℕ) : PrimrecPred (clique k) :=
  some_entry (p:=fun p b => weight b = k ∧ complete p b)
    (enum_primitive.comp fst) ((Primrec.eq.comp (weight_primitive.comp snd) (const k)).and
      complete_pred)

theorem clique_iff {G : Graph} {n : ℕ} (e : G.D ≃ Fin n) (k) :
    clique k (matrix G e) ↔ G.Clique k := by
  have eq (A) : complete (matrix G e) (bits e A) ↔
      ∀ i ∈ A, ∀ j ∈ A, j ≠ i → j ∈ G.miss i := by
    change (∀ i ∈ List.range n, marked _ i →
      ∀ j ∈ List.range n, marked _ j → j ≠ i → _) ↔ _
    simp only [row_all e,row_mark,row_edge,ne_eq,Fin.val_inj,e.injective.eq_iff]
  constructor
  · rintro ⟨b,hb,w,h⟩
    obtain ⟨A,rfl⟩ := (all_masks e b).mp hb
    exact ⟨_,(weight_bits e A).symm.trans w,(eq A).mp h⟩
  rintro ⟨A,w,h⟩
  exact ⟨_,(all_masks e _).mpr ⟨A,rfl⟩,(weight_bits e A).trans w,(eq A).mpr h⟩

end RateCut.Cert
