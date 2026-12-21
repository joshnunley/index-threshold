import Threshold.RateCap

/-! Composing two arm tests with an independent endpoint and a walk. -/

namespace RateCut
open Finset Function
open scoped Classical
noncomputable section

namespace Fraction
variable {a b c d x y z n : ℕ} {V W : Type} {r : ℝ}

inductive Node (A B C : Type) (n : ℕ)
  | bar (i : Fin (n+1))
  | tip
  | left (i : A)
  | right (i : B)
  | step (j : Fin n) (i : C)
  deriving Fintype

namespace Test
variable (P Q R : Test) (n : ℕ)

def combine : Test where
  D := Node P.D Q.D R.D n
  rule s u
    | .bar _ => False
    | .tip => u (.bar (Fin.last n))
    | .left i => P.rule (s ∨ u (.bar 0)) (fun j => u (.left j)) i
    | .right i => Q.rule (s ∨ u .tip) (fun j => u (.right j)) i
    | .step l i => R.rule (u (.bar l.castSucc) ∨ u (.bar l.succ)) (fun j => u (.step l j)) i
  mono := by
    intro s t u v a hs h
    cases a with
    | bar _ => exact id
    | tip => exact h _
    | left i => exact P.mono i (Or.imp hs (h _)) (fun _ => h _)
    | right i => exact Q.mono i (Or.imp hs (h _)) (fun _ => h _)
    | step l i => exact R.mono i (Or.imp (h _) (h _)) (fun _ => h _)
  clear := by
    intro s u a hs h
    cases a with
    | bar _ => exact id
    | tip => intro hu; cases h _ hu
    | left i =>
      apply P.clear i
      · rintro (h1|h1)
        · exact hs h1
        cases h _ h1
      intro j hj
      exact Node.left.inj (h _ hj)
    | right i =>
      apply Q.clear i
      · rintro (h1|h1)
        · exact hs h1
        cases h _ h1
      intro j hj
      exact Node.right.inj (h _ hj)
    | step l i =>
      apply R.clear i
      · rintro (h1|h1) <;> cases h _ h1
      intro j hj
      exact (Node.step.inj (h _ hj)).2

end Test

lemma walk {f : Box V r} (b z : ℕ) (v : Fin (n+1) → V) (t : V)
    (ht : f.g {t,v (Fin.last n)} = 2)
    (hv : ∀ i, f.g {v i} = 1)
    (h : ∀ i : Fin n, b*f.g {v i.castSucc,v i.succ} ≤ (b:ℝ)+z) :
    (2:ℝ)*b ≤ b*f.g {v 0,t} + n*(z:ℝ) := by
  suffices ∀ i : Fin (n+1), b*f.g {v i,t} ≤ b*f.g {v 0,t} + (i.val:ℝ)*z by
    have h1 := this (Fin.last n)
    rw [Fin.val_last,show ({v (Fin.last n),t} : Set V) = {t,v (Fin.last n)} by grind,
      ht,mul_comm (b:ℝ) 2] at h1
    exact h1
  intro i
  induction i using Fin.induction with
  | zero => simp
  | succ i ih =>
    have hs := f.merge {v i.castSucc,v i.succ} {v i.castSucc,t}
      (U:={v i.succ,t}) (T:={v i.castSucc}) (by grind) (by grind)
    rw [hv] at hs
    rw [Fin.val_succ,Nat.cast_add,Nat.cast_one]
    rw [Fin.val_castSucc] at ih
    linarith [h i,mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg b)]

end Fraction

end
end RateCut
