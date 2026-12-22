import Programs.Pack

namespace RateCut.Cert.Fold
open Half Primrec
open scoped Classical
noncomputable section

abbrev Pattern := ℕ × List ℕ

def pat {n : ℕ} (x : Point n) (S : Set (Point n)) : Pattern :=
  (symbol x,collect (fun y => y ∈ S) symbol)

def library (n : ℕ) : List Pattern :=
  collect (fun z : Point n × Set (Point n) => Want empty n z.1 z.2)
    (fun z => pat z.1 z.2)

def rowAt (l : List Tag) (i : ℕ) (r : Pattern) : Entry :=
  (place i r.1,l.map fun t => decide (t ∈ r.2.map (place i)))

def reads (n : ℕ) (p : MatrixCode) (i : ℕ) (t : Tag) : Prop :=
  t.2 = key (false,Port.payload (n:=n)) ∧ (p.2.getD i []).getD t.1 false = true

def cross (n : ℕ) (l : List Tag) (p : MatrixCode) (i : ℕ) : Entry :=
  ((i,key (false,Port.mate (n:=n))),l.map fun t => decide (reads n p i t))

def block (n : ℕ) (l : List Tag) (p : MatrixCode) (i : ℕ) :=
  cross n l p i :: (library n).map (rowAt l i)

def vacant (l : List Tag) : Entry := ((0,0),l.map fun _ => false)

def rules (n : ℕ) (l : List Tag) (p : MatrixCode) :=
  vacant l :: (List.range p.1).flatMap (block n l p)

def table (n : ℕ) (p : MatrixCode) :=
  pack (labels n p.1) (rules n (labels n p.1) p)

variable {α : Type} [Primcodable α]
lemma prow {l : α → List Tag} {i : α → ℕ} {r : α → Pattern}
    (hl : Primrec l) (hi : Primrec i) (hr : Primrec r) :
    Primrec (fun a => rowAt (l a) (i a) (r a)) := by
  have hm : Primrec (fun a => (r a).2.map (place (i a))) :=
    list_map (snd.comp hr) (show Primrec₂
      (fun a => fun v : ℕ => place (i a) v) from pplace.comp (hi.comp fst) snd)
  exact (pplace.comp hi (fst.comp hr)).pair (list_map hl
    (show Primrec₂ (fun a => fun z : Tag => decide (z ∈ (r a).2.map (place (i a)))) from
      (Bundle.contains snd (hm.comp fst)).decide))

lemma pcross (n : ℕ) {l : α → List Tag} {p : α → MatrixCode} {i : α → ℕ}
    (hl : Primrec l) (hp : Primrec p) (hi : Primrec i) :
    Primrec (fun a => cross n (l a) (p a) (i a)) := by
  have h : PrimrecRel (fun a => fun t => reads n (p a) (i a) t) :=
    (Primrec.eq.comp (snd.comp snd) (const (key (false,Port.payload (n:=n))))).and
      (Primrec.eq.comp ((list_getD false).comp
        (((list_getD []).comp (snd.comp hp) hi).comp fst) (fst.comp snd)) (const true))
  exact (hi.pair (const _)).pair (list_map hl h.decide)

lemma pblock (n : ℕ) {l : α → List Tag} {p : α → MatrixCode} {i : α → ℕ}
    (hl : Primrec l) (hp : Primrec p) (hi : Primrec i) :
    Primrec (fun a => block n (l a) (p a) (i a)) :=
  list_cons.comp (pcross n hl hp hi) (list_map (const (library n))
    (show Primrec₂ (fun a => fun r => rowAt (l a) (i a) r) from
      prow (hl.comp fst) (hi.comp fst) snd))

theorem table_primitive (n : ℕ) : Primrec (table n) := by
  have hl : Primrec (fun p : MatrixCode => labels n p.1) := (plabels n).comp fst
  have hv : Primrec (fun p : MatrixCode => vacant (labels n p.1)) :=
    (const (0,0)).pair (list_map hl (show Primrec₂
      (fun _ : MatrixCode => fun _ : Tag => false) from const false))
  exact ppack.comp hl (list_cons.comp hv (list_flatMap (list_range.comp fst)
    (show Primrec₂ (fun p : MatrixCode => block n (labels n p.1) p) from
      pblock n (hl.comp fst) fst snd)))

end
end RateCut.Cert.Fold
