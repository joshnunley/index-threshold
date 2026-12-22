import Programs.Known

namespace RateCut.Cert.DiagramCode
open Primrec
open scoped Classical
noncomputable section

def entry (l : List Tag) (t : Tag) (s : Tag → Prop) : Fold.Entry :=
  (t,l.map fun y => decide (¬ y = t ∧ ¬ s y))

def row (l : List Tag) (s : Tag → Prop) (t : Tag) :=
  if s t then [entry l t s] else []

def rowList (l : List Tag) (s : Tag → Prop) := l.flatMap (row l s)

variable {α : Type} [Primcodable α] {l : α → List Tag} {t : α → Tag}
  {s : α → Tag → Prop}

lemma pentry (hl : Primrec l) (ht : Primrec t) (hs : PrimrecRel s) :
    Primrec (fun a => entry (l a) (t a) (s a)) :=
  ht.pair (list_map hl (show Primrec₂
    (fun a => fun y : Tag => decide (¬ y = t a ∧ ¬ s a y)) from
    ((Primrec.eq.comp snd (ht.comp fst)).not.and (PrimrecPred.not hs)).decide))

lemma prows (hl : Primrec l) (hs : PrimrecRel s) :
    Primrec (fun a => rowList (l a) (s a)) := by
  have h : PrimrecRel (fun x : α × Tag => fun y => s x.1 y) := hs.comp (fst.comp fst) snd
  exact list_flatMap hl (show Primrec₂ (fun a => row (l a) (s a)) from
    Primrec.ite hs (singleton (pentry (hl.comp fst) snd h)) (const []))

variable {c : α → Data} {r : α → Four} {i : α → ℕ} {z : α → Bool}

lemma patNode (hc : Primrec c) (hi : Primrec i) (ht : Primrec t) :
    PrimrecPred (fun a => atNode (c a) (i a) (t a)) := by
  have hp := some_entry (p:=fun a (w : Four) => w.1 = (t a).2 ∧
      (w.2.1 = i a ∨ w.2.2.1 = i a)) (fst.comp (snd.comp (snd.comp hc)))
    ((Primrec.eq.comp (fst.comp snd) ((snd.comp ht).comp fst)).and
      ((Primrec.eq.comp (fst.comp (snd.comp snd)) (hi.comp fst)).or
      (Primrec.eq.comp (fst.comp (snd.comp (snd.comp snd))) (hi.comp fst))))
  exact (Primrec.eq.comp (fst.comp ht) (nat_add.comp hi (const 4))).or
    (((Primrec.eq.comp (fst.comp ht) (const 0)).and hp).or
    ((Primrec.eq.comp (fst.comp ht) (const 1)).and (Primrec.eq.comp (snd.comp ht) hi)))

lemma pallData (hz : Primrec z) (ht : Primrec t) :
    PrimrecPred (fun a => allData (z a) (t a)) :=
  (nat_le.comp (const 4) (fst.comp ht)).or
    (((Primrec.eq.comp (fst.comp ht) (const 2)).and (Primrec.eq.comp hz (const false))).or
    ((Primrec.eq.comp (fst.comp ht) (const 3)).and (Primrec.eq.comp hz (const true))))

lemma pspread (hi : Primrec i) (ht : Primrec t) :
    PrimrecPred (fun a => spread (i a) (t a)) :=
  ((nat_le.comp (const 4) (fst.comp ht)).and
    (Primrec.eq.comp (fst.comp ht) (nat_add.comp hi (const 4))).not).or
    ((Primrec.eq.comp (fst.comp ht) (const 0)).or (Primrec.eq.comp (fst.comp ht) (const 2)))

lemma pbyPort (hc : Primrec c) (hr : Primrec r) (ht : Primrec t) :
    PrimrecPred (fun a => byPort (c a) (r a) (t a)) := by
  have x := fst.comp ht
  have y := snd.comp ht
  have p := snd.comp hr
  have q := snd.comp p
  exact ((nat_le.comp (const 4) x).and
    ((implies (Primrec.eq.comp x (nat_add.comp (fst.comp p) (const 4)))
      (Primrec.eq.comp y (fst.comp (fst.comp (snd.comp hc)))).not).and
      (implies (Primrec.eq.comp x (nat_add.comp (fst.comp q) (const 4)))
      (Primrec.eq.comp y (snd.comp q)).not))).or
    (((Primrec.eq.comp x (const 0)).and (Primrec.eq.comp y (fst.comp hr)).not).or
      ((Primrec.eq.comp x (const 3)).or
      ((Primrec.eq.comp x (const 1)).and (Primrec.eq.comp y (fst.comp q)))))

lemma pbySquare (hr : Primrec r) (ht : Primrec t) :
    PrimrecPred (fun a => bySquare (r a) (t a)) := by
  have x := fst.comp ht
  have y := snd.comp ht
  have p := snd.comp hr
  have q := snd.comp p
  exact (nat_le.comp (const 4) x).or
    (((Primrec.eq.comp x (const 0)).and ((Primrec.eq.comp y (fst.comp hr)).not.and
    ((Primrec.eq.comp y (fst.comp p)).not.and ((Primrec.eq.comp y (fst.comp q)).not.and
    (Primrec.eq.comp y (snd.comp q)).not)))).or
    ((Primrec.eq.comp x (const 1)).and (Primrec.eq.comp y (const 0)).not))

lemma pbyPair (hc : Primrec c) (ht : Primrec t) :
    PrimrecPred (fun a => byPair (c a) (t a)) := by
  have x := fst.comp ht
  have y := snd.comp ht
  have q := snd.comp (fst.comp (snd.comp hc))
  exact (nat_le.comp (const 4) x).or
    (((Primrec.eq.comp x (const 0)).and ((Primrec.eq.comp y (fst.comp q)).not.and
      (Primrec.eq.comp y (snd.comp q)).not)).or
    ((Primrec.eq.comp x (const 1)).and
      ((Primrec.eq.comp y (const 0)).or (Primrec.eq.comp y (const 2)))))
end
end RateCut.Cert.DiagramCode
