import Programs.Numbered

/-! Disjoint copies of a receiver table. Invalid demands and masks are
    ignored even when a supplied exact table contains auxiliary junk. -/
namespace RateCut.Cert.Copies
open Primrec
open scoped Classical
noncomputable section

abbrev Row := ℕ × Bits

def labels (b n : ℕ) : List Fold.Tag :=
  ((List.range b).flatMap fun j => (List.range n).map fun i => (j,i)).dedup

def valid (n : ℕ) (a : Row) := a.1 < n ∧ a.2.length = n

def entry (l : List Fold.Tag) (j : ℕ) (a : Row) : Fold.Entry :=
  ((j,a.1),l.map fun y => decide (¬ y.1 = j ∨ a.2.getD y.2 false = true))

def emit (l : List Fold.Tag) (n j : ℕ) (a : Row) :=
  if valid n a then [entry l j a] else []

def entries (b : ℕ) (c : Bundle.Spec) :=
  (List.range b).flatMap fun j => c.2.flatMap (emit (labels b c.1) c.1 j)

def many (b : ℕ) (c : Bundle.Spec) := Fold.pack (labels b c.1) (entries b c)

variable {α : Type} [Primcodable α]
lemma plabels : Primrec₂ labels := by
  have h : Primrec₂ (fun t : ℕ × ℕ => fun j : ℕ =>
      (List.range t.2).map fun i => (j,i)) :=
    list_map (list_range.comp (snd.comp fst))
      (show Primrec₂ (fun t : (ℕ × ℕ) × ℕ => fun i : ℕ => (t.2,i)) from
        (snd.comp fst).pair snd)
  exact Bundle.unique.comp (list_flatMap (list_range.comp fst) h)

lemma pemit {l : α → List Fold.Tag} {n j : α → ℕ} {a : α → Row} (hl : Primrec l)
    (hn : Primrec n) (hj : Primrec j) (ha : Primrec a) :
    Primrec (fun x => emit (l x) (n x) (j x) (a x)) := by
  have h : PrimrecRel (fun x => fun y : Fold.Tag =>
      ¬ y.1 = j x ∨ (a x).2.getD y.2 false = true) :=
    (Primrec.eq.comp (fst.comp snd) (hj.comp fst)).not.or
      (Primrec.eq.comp ((list_getD false).comp ((snd.comp ha).comp fst)
        (snd.comp snd)) (const true))
  have hv : PrimrecPred (fun x => valid (n x) (a x)) :=
    (nat_lt.comp (fst.comp ha) hn).and
      (Primrec.eq.comp (list_length.comp (snd.comp ha)) hn)
  exact Primrec.ite hv (singleton ((hj.pair (fst.comp ha)).pair
    (list_map hl h.decide))) (const [])

theorem primitive : Primrec₂ many := by
  have hl : Primrec (fun t : ℕ × Bundle.Spec => labels t.1 t.2.1) :=
    plabels.comp fst (fst.comp snd)
  have h : Primrec₂ (fun t : ℕ × Bundle.Spec => fun j =>
      t.2.2.flatMap (emit (labels t.1 t.2.1) t.2.1 j)) :=
    list_flatMap (snd.comp (snd.comp fst)) (show Primrec₂
      (fun x : (ℕ × Bundle.Spec) × ℕ =>
        emit (labels x.1.1 x.1.2.1) x.1.2.1 x.2) from
      pemit (hl.comp (fst.comp fst)) (fst.comp (snd.comp (fst.comp fst)))
        (snd.comp fst) snd)
  exact Fold.ppack.comp hl (list_flatMap (list_range.comp fst) h)

end
end RateCut.Cert.Copies
