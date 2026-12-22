import Mathlib

/-! Primitive recursive checking and c.e. feasibility of finite tables
    of additive weak inequalities in nonnegative integer variables. -/
namespace RateCut.Cert
abbrev Row := List ℕ × List ℕ
abbrev System := List Row

def val (x t : List ℕ) := t.foldr (fun i n => x.getD i 0 + n) 0

def accepts (x : List ℕ) (R : System) :=
  R.foldr (fun r ok => decide (val x r.1 ≤ val x r.2) && ok) (decide (0 < x.getD 0 0))

theorem accepts_iff (x : List ℕ) (R : System) :
    accepts x R = true ↔ 0 < x.getD 0 0 ∧ ∀ r ∈ R, val x r.1 ≤ val x r.2 := by
  induction R with
  | nil => simp [accepts]
  | cons r R ih =>
    change (decide (val x r.1 ≤ val x r.2) && accepts x R) = true ↔ _
    simp [ih,and_left_comm]

lemma value_primitive : Primrec₂ val := by
  let h (a : List ℕ × List ℕ) (b : ℕ × ℕ) := a.1.getD b.1 0 + b.2
  have hh : Primrec₂ h := Primrec.nat_add.comp
    ((Primrec.list_getD 0).comp (Primrec.fst.comp Primrec.fst)
      (Primrec.fst.comp Primrec.snd)) (Primrec.snd.comp Primrec.snd)
  exact Primrec.list_foldr Primrec.snd (Primrec.const 0) hh

lemma primitive : Primrec₂ accepts := by
  let h (a : List ℕ × System) (b : Row × Bool) :=
    decide (val a.1 b.1.1 ≤ val a.1 b.1.2) && b.2
  have hh : Primrec₂ h := Primrec.and.comp
    (Primrec.nat_le.decide.comp
      (value_primitive.comp (Primrec.fst.comp Primrec.fst)
        (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)))
      (value_primitive.comp (Primrec.fst.comp Primrec.fst)
        (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)))) (Primrec.snd.comp Primrec.snd)
  exact Primrec.list_foldr Primrec.snd (Primrec.nat_lt.decide.comp
    (Primrec.const 0) ((Primrec.list_getD 0).comp Primrec.fst (Primrec.const 0))) hh

theorem search {R : ℕ → System} (h : Computable R) :
    REPred (fun i => ∃ x, accepts x (R i) = true) := by
  let f (i k : ℕ) := accepts (Denumerable.ofNat (List ℕ) k) (R i)
  have hf : Computable₂ f := primitive.to_comp.comp
    ((Primrec.ofNat _).to_comp.comp Computable.snd) (h.comp Computable.fst)
  have hp : Partrec₂ (fun i k => Part.some (f i k)) := hf
  apply (Partrec.rfind hp).dom_re.of_eq
  intro i
  refine (Nat.rfind_dom (p:=fun k => Part.some (f i k))).trans ?_
  constructor
  · rintro ⟨k,hk,_⟩
    exact ⟨Denumerable.ofNat (List ℕ) k,(Part.mem_some_iff.mp hk).symm⟩
  rintro ⟨x,hx⟩
  refine ⟨Encodable.encode x,?_,fun _ => trivial⟩
  simp [f,Denumerable.ofNat_encode,hx]

end RateCut.Cert
