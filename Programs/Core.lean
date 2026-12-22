import Programs.Build

namespace RateCut.Cert.Fold
open Primrec
open scoped Classical
noncomputable section

def half (n : ℕ) (c : Bundle.Spec) := table n (Bundle.output (2*n+3) c)

theorem phalf (n : ℕ) : Primrec (half n) :=
  (table_primitive n).comp (Bundle.primitive.comp (const _) Primrec.id)

theorem half_ok {A : Board} {c : Bundle.Spec} (h : Bundle.represents A c) (n : ℕ) :
    Bundle.represents (A.doubleAt n) (half n c) :=
  table_ok (Bundle.correct h (2*n+3)) n

def lower (a : ℕ) (c : Bundle.Spec) : Bundle.Spec :=
  if _ : a = 0 then c else lower (a/2) (half (a/2) (Bundle.padded (1-a%2) c))
termination_by a
decreasing_by omega

lemma plower (a : ℕ) : Primrec (lower a) := by
  induction a using Nat.strong_induction_on with
  | h a ih =>
    by_cases h : a = 0
    · exact Primrec.id.of_eq (by intro; rw [lower]; split <;> rfl)
    exact ((ih (a/2) (by omega)).comp ((phalf (a/2)).comp
      (Bundle.primitive_padded.comp (const (1-a%2)) Primrec.id))).of_eq
        (by intro; symm; rw [lower]; split <;> first | rfl | contradiction)

lemma lower_ok {A : Board} {c : Bundle.Spec} (h : Bundle.represents A c) (a : ℕ) :
    Bundle.represents (A.reduce a) (lower a c) := by
  induction a using Nat.strong_induction_on generalizing A c with
  | h a ih =>
    rw [Board.reduce,lower]
    split
    · exact h
    exact ih (a/2) (by omega) (half_ok (Bundle.padded_ok h _) _)

def step (c : Bundle.Spec) := half 0 (Bundle.raise c)
def loops (j : ℕ) (c : Bundle.Spec) := step^[j] c

lemma ploops : Primrec₂ loops := by
  have ps : Primrec step := (phalf 0).comp Bundle.primitive_raise
  have h := nat_rec (Primrec.id (α:=Bundle.Spec))
    (show Primrec₂ (fun _ : Bundle.Spec => fun t : ℕ × Bundle.Spec => step t.2)
      from ps.comp (snd.comp snd))
  apply (h.comp snd fst).of_eq
  rintro ⟨j,c⟩
  change Nat.rec c (fun _ a => step a) j = step^[j] c
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply'];exact congrArg step ih

lemma loops_ok {A : Board} {c : Bundle.Spec} (h : Bundle.represents A c) (j : ℕ) :
    Bundle.represents (A.compress j) (loops j c) := by
  unfold Board.compress loops
  induction j with
  | zero => exact h
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact half_ok (Bundle.raise_ok ih) 0

def directed (a j : ℕ) (p : MatrixCode) :=
  Bundle.output 2 (loops j (lower a (Bundle.padded 3 (Bundle.requests p))))

theorem pdirected (a : ℕ) : Primrec₂ (directed a) :=
  Bundle.primitive.comp (const 2) (ploops.comp fst ((plower a).comp
    (Bundle.primitive_padded.comp (const 3) (Bundle.primitive_requests.comp snd))))

theorem directed_ok {G : Graph} {p : MatrixCode} (h : Padding.numbered G p) (a j : ℕ) :
    Padding.numbered (G.board.directedThree a 1 j) (directed a j p) :=
  Bundle.correct (loops_ok (lower_ok (Bundle.padded_ok
    (Bundle.one_copy (Bundle.requests_ok h)) 3) a) j) 2
end
end RateCut.Cert.Fold
