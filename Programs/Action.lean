import Programs.Faces

/-! Labels act by permutations on columns over a fourth joint. If every permutation action of a
    table of products fixes a word, the two observations of that word and the unit coincide. -/

namespace RateCut.Force
open Finset
open scoped Classical
noncomputable section

/-- A table of formal products with a unit and two-sided inverses. -/
structure Table (L : Type) where
  e : L
  R : L → L → L → Prop
  left : ∀ x, R e x x
  right : ∀ x, R x e x
  inv : ∀ x, ∃ y, R x y e ∧ R y x e

/-- A map to permutations that respects the listed products. -/
structure Table.Respects {L : Type} (t : Table L) {S : Type} (π : L → Equiv.Perm S) : Prop where
  unit : π t.e = 1
  mul : ∀ x y z, t.R x y z → π x * π y = π z

/-- The label acts trivially in each action of the table. -/
def Table.Trivial {L : Type} (t : Table L) (w : L) : Prop :=
  ∀ (S : Type) (π : L → Equiv.Perm S), t.Respects π → π w = 1

namespace Space
variable {X : Space} {U : Fin 4 → ℕ} {L : Type} {t : Table L}

abbrev up (i : Fin 3) : Fin 4 := i.castSucc

/-- Observations for the labels on three joints, and one column over the fourth joint. -/
structure Labels (X : Space) (U : Fin 4 → ℕ) (t : Table L) (V : L → Fin 3 → Fin 3 → ℕ)
    (c : Fin 3 → ℕ) : Prop where
  frame : X.Frame U
  face : ∀ x y z, t.R x y z → ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
    X.Face U (up i) (up j) (up k) (V x i j) (V y j k) (V z i k)
  start : ∀ i j, i ≠ j → X.Face U (up i) (up j) 3 (V t.e i j) (c j) (c i)

variable {V : L → Fin 3 → Fin 3 → ℕ} {c : Fin 3 → ℕ}

lemma exists_third (i j : Fin 3) : ∃ k, i ≠ k ∧ j ≠ k := by revert i j; decide

lemma exists_others (i : Fin 3) : ∃ j k, i ≠ j ∧ i ≠ k ∧ j ≠ k := by revert i; decide

lemma up_ne (i : Fin 3) : up i ≠ 3 := (Fin.castSucc_lt_last i).ne

variable (X U V t) in
/-- A coherent column. -/
def Column := {p : Fin 3 → ℕ // ∀ i j, i ≠ j → X.Face U (up i) (up j) 3 (V t.e i j) (p j) (p i)}

variable (X U V) in
/-- The label `x` takes one column to another. -/
def Act (x : L) (p q : Fin 3 → ℕ) : Prop :=
  ∀ i j, i ≠ j → X.Face U (up i) (up j) 3 (V x i j) (p j) (q i)

section
variable (h : X.Labels U t V c)
include h

lemma act_exists (x : L) (p : Column X U t V) : ∃ q : Column X U t V, Act X U V x p.1 q.1 := by
  have one (i : Fin 3) : ∃ w, ∀ j, i ≠ j → X.Face U (up i) (up j) 3 (V x i j) (p.1 j) w := by
    obtain ⟨j,k,hij,hik,hjk⟩ := exists_others i
    obtain ⟨w,h1,h2⟩ := product h.frame (h.face x t.e x (t.right x) i j k hij hjk hik)
      (p.2 j k hjk) (up_ne i)
    refine ⟨w,fun m hm => ?_⟩
    have : m = j ∨ m = k := by omega
    rcases this with rfl|rfl
    · exact h1
    exact h2
  choose q hq using one
  refine ⟨⟨q,fun i j hij => ?_⟩,hq⟩
  obtain ⟨k,hik,hjk⟩ := exists_third i j
  exact fourth h.frame (h.face _ _ _ (t.left x) i j k hij hjk hik)
    (hq j k hjk).turn (hq i k hik).turn

lemma act_unique {x : L} {p q p' q' : Fin 3 → ℕ} (hp : Act X U V x p q) (hp' : Act X U V x p' q')
    (s : ∀ i, X.Same (p i) (p' i)) (i : Fin 3) : X.Same (q i) (q' i) := by
  obtain ⟨j,-,hij,-,-⟩ := exists_others i
  exact unique h.frame ((hp i j hij).replace (hp' i j hij).jk (s j)) (hp' i j hij)

lemma act_mul {x y z : L} (r : t.R x y z) {p q s : Fin 3 → ℕ} (hy : Act X U V y p q)
    (hx : Act X U V x q s) : Act X U V z p s := by
  intro i k hik
  obtain ⟨j,hij,hkj⟩ := exists_third i k
  exact fourth h.frame (h.face _ _ _ r i j k hij hkj.symm hik).turn
    (hy j k hkj.symm).swap.turn (hx i j hij).turn

omit h in
lemma column_unit (p : Column X U t V) (i : Fin 3) : X.F {p.1 i} = 1 := by
  obtain ⟨j,-,hij,-,-⟩ := exists_others i
  exact (p.2 i j hij).ik.unit

variable (X U t V) in
omit h in
/-- Columns up to the content of their entries. -/
def columns : Setoid (Column X U t V) where
  r p q := ∀ i, X.Same (p.1 i) (q.1 i)
  iseqv := by
    refine ⟨fun p i => ?_,fun s i => (s i).symm,fun s s' i => (s i).trans (s' i) ?_⟩
    · unfold Same
      rw [pair_eq_singleton,column_unit p i]
    exact column_unit _ i

def step (x : L) : Quotient (columns X U t V) → Quotient (columns X U t V) :=
  letI := columns X U t V
  Quotient.lift (fun p => ⟦(act_exists h x p).choose⟧) fun p p' s =>
    Quotient.sound (act_unique h (act_exists h x p).choose_spec (act_exists h x p').choose_spec s)

lemma step_eq {x : L} {p q : Column X U t V} (a : Act X U V x p.1 q.1) :
    step h x (Quotient.mk (columns X U t V) p) = Quotient.mk (columns X U t V) q :=
  letI := columns X U t V
  Quotient.sound (act_unique h (act_exists h x p).choose_spec a fun i => by
    unfold Same
    rw [pair_eq_singleton,column_unit p i])

lemma step_mul {x y z : L} (r : t.R x y z) (a : Quotient (columns X U t V)) :
    step h x (step h y a) = step h z a := by
  induction a using Quotient.inductionOn with
  | _ p =>
    obtain ⟨q,hq⟩ := act_exists h y p
    obtain ⟨s,hs⟩ := act_exists h x q
    rw [step_eq h hq,step_eq h hs,step_eq h (act_mul h r hq hs)]

lemma step_unit (a : Quotient (columns X U t V)) : step h t.e a = a := by
  induction a using Quotient.inductionOn with
  | _ p => exact step_eq h p.2

def permutation (x : L) : Equiv.Perm (Quotient (columns X U t V)) where
  toFun := step h x
  invFun := step h (t.inv x).choose
  left_inv a := by rw [step_mul h (t.inv x).choose_spec.2,step_unit]
  right_inv a := by rw [step_mul h (t.inv x).choose_spec.1,step_unit]

lemma respects : t.Respects (permutation h) where
  unit := Equiv.ext fun a => step_unit h a
  mul _ _ _ r := Equiv.ext fun a => step_mul h r a

/-- A trivial label has the same observations as the unit. -/
theorem same_of_trivial {w : L} (tr : t.Trivial w) {i j : Fin 3} (hij : i ≠ j) :
    X.Same (V w i j) (V t.e i j) := by
  let c' : Column X U t V := ⟨c,h.start⟩
  obtain ⟨q,hq⟩ := act_exists h w c'
  have h1 : step h w (Quotient.mk (columns X U t V) c') = Quotient.mk (columns X U t V) c' :=
    Equiv.ext_iff.mp (tr _ _ (respects h)) (Quotient.mk (columns X U t V) c')
  rw [step_eq h hq] at h1
  have s : ∀ i, X.Same (q.1 i) (c i) := Quotient.exact (s:=columns X U t V) h1
  have f := (hq i j hij).swap.replace (h.start i j hij).swap.jk (s i)
  exact unique h.frame f.turn (h.start i j hij).swap.turn

end
end Space
end
end RateCut.Force
