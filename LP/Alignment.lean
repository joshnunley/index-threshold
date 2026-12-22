import LP.Quantifiers

/-! For each demand use a mask containing the demand, avoiding its
    missing messages and constant on each missing row. -/
namespace RateCut.Cert
open scoped Classical
open Threshold Primrec

def marked (b : Bits) (j : ℕ) := field b j = true
def edgeAt (p : MatrixCode) (i j : ℕ) := marked (p.2.getD i []) j

def uniform (p : MatrixCode) (b : Bits) (i : ℕ) :=
  (∀ j ∈ List.range p.1, edgeAt p i j → marked b j) ∨
  (∀ j ∈ List.range p.1, edgeAt p i j → ¬ marked b j)

def good (p : MatrixCode) (i : ℕ) (b : Bits) :=
  marked b i ∧ (∀ j ∈ List.range p.1, edgeAt p i j → ¬ marked b j) ∧
    ∀ j ∈ List.range p.1, uniform p b j

def aligned (p : MatrixCode) :=
  ∀ i ∈ List.range p.1, ∃ b ∈ enumerate p.1, good p i b

variable {α : Type} [Primcodable α] {a : α → MatrixCode} {b : α → Bits} {i j : α → ℕ}

lemma mark_pred (hb : Primrec b) (hj : Primrec j) :
    PrimrecPred (fun x => marked (b x) (j x)) :=
  Primrec.eq.comp ((list_getD false).comp hb hj) (const true)

lemma edge_pred (ha : Primrec a) (hi : Primrec i) (hj : Primrec j) :
    PrimrecPred (fun x => edgeAt (a x) (i x) (j x)) :=
  mark_pred ((list_getD []).comp (snd.comp ha) hi) hj

lemma uniform_pred (ha : Primrec a) (hb : Primrec b) (hi : Primrec i) :
    PrimrecPred (fun x => uniform (a x) (b x) (i x)) := by
  have e : PrimrecPred (fun t : α × ℕ => edgeAt (a t.1) (i t.1) t.2) :=
    edge_pred (ha.comp fst) (hi.comp fst) snd
  have m : PrimrecPred (fun t : α × ℕ => marked (b t.1) t.2) :=
    mark_pred (hb.comp fst) snd
  have r := list_range.comp (fst.comp ha)
  exact (universal r (p:=fun x k => edgeAt (a x) (i x) k → marked (b x) k) (implies e m)).or
    (universal r (p:=fun x k => edgeAt (a x) (i x) k → ¬ marked (b x) k) (implies e m.not))

lemma good_pred (ha : Primrec a) (hi : Primrec i) (hb : Primrec b) :
    PrimrecPred (fun x => good (a x) (i x) (b x)) := by
  have r := list_range.comp (fst.comp ha)
  refine (mark_pred hb hi).and (PrimrecPred.and ?_ ?_)
  · exact universal r (p:=fun x k => edgeAt (a x) (i x) k → ¬ marked (b x) k)
      (implies (edge_pred (ha.comp fst) (hi.comp fst) snd) (mark_pred (hb.comp fst) snd).not)
  exact universal r (p:=fun x k => uniform (a x) (b x) k)
    (uniform_pred (ha.comp fst) (hb.comp fst) snd)

theorem aligned_pred : PrimrecPred aligned := by
  let P (x : MatrixCode) (i : ℕ) := ∃ b ∈ enumerate x.1, good x i b
  apply universal (p:=P) (list_range.comp fst)
  exact some_entry (f:=fun t : MatrixCode × ℕ => enumerate t.1.1)
    (p:=fun t => good t.1 t.2) (enum_primitive.comp (fst.comp fst))
    (good_pred (fst.comp fst) (snd.comp fst) snd)

end RateCut.Cert
