import Programs.Canonical
import Edge.Count

/-! The integer count and its action on a computably represented family. -/
namespace RateCut.Cert.Padding
open Primrec
open scoped Classical
noncomputable section

lemma two_pow : Primrec (fun k : ℕ => 2^k : ℕ → ℕ) := by
  have h := nat_rec (const (α:=ℕ) (1:ℕ))
    (show Primrec₂ (fun _ : ℕ => fun p : ℕ × ℕ => p.2*2) from
      nat_mul.comp (snd.comp snd) (const 2))
  apply (h.comp (const 0) Primrec.id).of_eq
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ]
    exact congrArg (· * 2) ih

def scan (x : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => if 2^(k+1) ≤ x then k+1 else scan x k

lemma scan_primitive : Primrec₂ scan := by
  let f (x : ℕ) (p : ℕ × ℕ) := if 2^(p.1+1) ≤ x then p.1+1 else p.2
  have s : Primrec (fun p : ℕ × ℕ × ℕ => p.2.1+1) :=
    nat_add.comp (fst.comp snd) (const 1)
  have hf : Primrec₂ f := by
    apply (Primrec.cond (nat_le.decide.comp (two_pow.comp s) fst) s (snd.comp snd)).of_eq
    rintro ⟨x,k,y⟩
    by_cases h : 2^(k+1) ≤ x <;> simp [f,h]
  apply (nat_rec (const 0) hf).of_eq
  intro x k
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [scan]
    exact congrArg (fun y => f x (k,y)) ih

lemma scan_eq (x k : ℕ) : scan x k = min k (Nat.log 2 x) := by
  induction k with
  | zero => simp [scan]
  | succ k ih =>
    rw [scan,ih]
    split
    · rename_i h
      exact (min_eq_left (Nat.le_log_of_pow_le (by decide) h)).symm
    rename_i h
    have le : Nat.log 2 x ≤ k := by
      by_cases hx : x = 0
      · simp [hx]
      by_contra! lt
      exact h ((Nat.pow_le_pow_right (by decide : 0 < 2) lt).trans (Nat.pow_log_le_self 2 hx))
    rw [min_eq_right le,min_eq_right (Nat.le_succ_of_le le)]

theorem log_primitive : Primrec (Nat.log 2) := by
  apply (scan_primitive.comp Primrec.id Primrec.id).of_eq
  intro k
  exact (scan_eq k k).trans (min_eq_right (Nat.log_le_self _ _))

theorem count_primitive (v w : ℕ) : Primrec (fun n => Graph.count n v w) :=
  nat_add.comp (log_primitive.comp (nat_mul.comp
    (nat_mul.comp (nat_mul.comp (const 3) Primrec.id) (const (v+1))) (const (w+1)))) (const 1)

theorem counts {X : ℕ → Graph} {p : ℕ → MatrixCode} (v w : ℕ)
    (hp : Computable p) (hx : ∀ i, numbered (X i) (p i)) :
    Computable (fun i => Graph.count (Fintype.card (X i).D) v w) := by
  apply ((count_primitive v w).to_comp.comp (Computable.fst.comp hp)).of_eq
  intro i
  obtain ⟨m,f,h⟩ := hx i
  rw [h]
  exact congrArg (fun n => Graph.count n v w) ((Fintype.card_congr f).trans (Fintype.card_fin _)).symm

variable {A : Type 1} {σ : Type} [Primcodable σ]

/-- A representation of an intermediate object need not be unique.
    The same one-step program works at every round. -/
theorem repeat_program {R : A → σ → Prop} {initial : ℕ → A} {start : ℕ → σ}
    {transition : A → A} {advance : σ → σ} {j : ℕ → ℕ}
    (hs : Computable start) (ha : Computable advance)
    (base : ∀ i, R (initial i) (start i))
    (next : ∀ a x, R a x → R (transition a) (advance x)) (hj : Computable j) :
    ∃ p : ℕ → σ, Computable p ∧ ∀ i, R (transition^[j i] (initial i)) (p i) := by
  have a : Computable₂ (fun _ : ℕ => fun t : ℕ × σ => advance t.2) :=
    ha.comp (Computable.snd.comp Computable.snd)
  refine ⟨_,Computable.nat_rec hj hs a,?_⟩
  intro i
  change R (transition^[j i] (initial i)) (Nat.rec (start i) (fun _ x => advance x) (j i))
  generalize j i = k
  induction k with
  | zero => exact base i
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact next _ _ ih

/-- Combine the actual count, a local simulation, and the output matrix
    functions. The local simulation and head and tail constructors are inputs. -/
theorem assembled {X : ℕ → Graph} {p : ℕ → MatrixCode} (v w : ℕ)
    (hp : Computable p) (hx : ∀ i, numbered (X i) (p i))
    {R : A → σ → Prop} {first : Graph → A} {start : MatrixCode → σ}
    {transition : A → A} {advance : σ → σ} {last : A → Graph} {emit : σ → MatrixCode}
    (hs : Computable start) (ha : Computable advance) (he : Computable emit)
    (base : ∀ H x, numbered H x → R (first H) (start x))
    (next : ∀ a x, R a x → R (transition a) (advance x))
    (endgame : ∀ a x, R a x → numbered (last a) (emit x)) (d : ℕ) :
    let Y := fun i => last (transition^[Graph.count (Fintype.card (X i).D) v w] (first (X i)))
    Computable (fun i => Cert.encode order ((Y i).shift d)) ∧
    Computable (fun i => Cert.encode order ((Y i).reciprocal.shift d)) := by
  intro Y
  obtain ⟨q,hq,r⟩ := repeat_program (initial:=fun i => first (X i)) (hs.comp hp) ha
    (fun i => base _ _ (hx i)) next (counts v w hp hx)
  exact final_codes (X:=Y) (he.comp hq)
    (fun i => endgame _ _ (r i)) (Computable.const d)

end
end RateCut.Cert.Padding
