import Programs.Finish
import LP.Quantifiers

namespace RateCut.Cert.Bundle
open Primrec
open scoped Classical
noncomputable section

abbrev Spec := ℕ × List (ℕ × Bits)
abbrev Token := ℕ × Bool × Bits × ℕ
def rows (n k : ℕ) : List Token := (List.range n).flatMap fun i =>
  ((enumerate n).map fun b => (i,false,b,0)) ++
    ((List.range k).map fun t => (i,true,[],t))

def arc (c : Spec) (x y : Token) : Prop :=
  (x.2.1 = true ∧ y.1 = x.1 ∧ ¬ y = x) ∨
  (x.2.1 = false ∧ (x.1,x.2.2.1) ∈ c.2 ∧ y.2.1 = false ∧
    x.2.2.1.getD y.1 false = true)

def output (k : ℕ) (c : Spec) : MatrixCode :=
  let l := (rows c.1 k).dedup
  (l.length,l.map fun x => l.map fun y => decide (arc c x y))

variable {α β : Type} [Primcodable α] [Primcodable β]

lemma contains {x : α → β} {l : α → List β} (hx : Primrec x) (hl : Primrec l) :
    PrimrecPred (fun a => x a ∈ l a) :=
  (some_entry (p:=fun a j => j = x a) hl (Primrec.eq.comp snd (hx.comp fst))).of_eq
    (by intro; simp)

lemma unique [DecidableEq β] : Primrec (@List.dedup β _) := by
  let st (_ : List β) (p : β × List β) := if p.1 ∈ p.2 then p.2 else p.1 :: p.2
  have hs : Primrec₂ st := Primrec.ite (contains (fst.comp snd) (snd.comp snd))
    (snd.comp snd) (list_cons.comp (fst.comp snd) (snd.comp snd))
  apply (list_foldr Primrec.id (const []) hs).of_eq
  intro l
  change List.foldr (fun b s => if b ∈ s then s else b :: s) [] l = l.dedup
  induction l with
  | nil => simp
  | cons i l ih => simp only [List.foldr_cons,ih,List.mem_dedup,List.dedup_cons]

lemma prows : Primrec₂ rows := by
  have hb : Primrec (fun a : (ℕ × ℕ) × ℕ =>
      (enumerate a.1.1).map fun b => (a.2,false,b,(0 : ℕ))) :=
    list_map (enum_primitive.comp (fst.comp fst)) (show Primrec₂
      (fun a : (ℕ × ℕ) × ℕ => fun b : Bits => (a.2,false,b,(0 : ℕ))) from
        (snd.comp fst).pair ((const false).pair (snd.pair (const 0))))
  have hk : Primrec (fun a : (ℕ × ℕ) × ℕ =>
      (List.range a.1.2).map fun t => (a.2,true,([] : Bits),t)) :=
    list_map (list_range.comp (snd.comp fst)) (show Primrec₂
      (fun a : (ℕ × ℕ) × ℕ => fun t : ℕ => (a.2,true,([] : Bits),t)) from
        (snd.comp fst).pair ((const true).pair ((const []).pair snd)))
  exact list_flatMap (list_range.comp fst) (show Primrec₂
    (fun a : ℕ × ℕ => fun i =>
      ((enumerate a.1).map fun b => (i,false,b,0)) ++
      ((List.range a.2).map fun t => (i,true,([] : Bits),t))) from list_append.comp hb hk)

lemma parc {c : α → Spec} {x y : α → Token} (hc : Primrec c)
    (hx : Primrec x) (hy : Primrec y) : PrimrecPred (fun a => arc (c a) (x a) (y a)) := by
  have b := fst.comp (snd.comp (snd.comp hx))
  exact ((Primrec.eq.comp (fst.comp (snd.comp hx)) (const true)).and
    ((Primrec.eq.comp (fst.comp hy) (fst.comp hx)).and (Primrec.eq.comp hy hx).not)).or
    ((Primrec.eq.comp (fst.comp (snd.comp hx)) (const false)).and
    ((contains ((fst.comp hx).pair b) (snd.comp hc)).and
    ((Primrec.eq.comp (fst.comp (snd.comp hy)) (const false)).and
    (Primrec.eq.comp ((list_getD false).comp b (fst.comp hy)) (const true)))))

theorem primitive : Primrec₂ output := by
  have hl : Primrec (fun a : ℕ × Spec => (rows a.2.1 a.1).dedup) :=
    unique.comp (prows.comp (fst.comp snd) fst)
  have hr : Primrec₂ (fun a : ℕ × Spec => fun x : Token =>
      (rows a.2.1 a.1).dedup.map fun y => decide (arc a.2 x y)) :=
    list_map (hl.comp fst) (show Primrec₂ (fun p : (ℕ × Spec) × Token =>
      fun y : Token => decide (arc p.1.2 p.2 y)) from
      (parc (snd.comp (fst.comp fst)) (snd.comp fst) snd).decide)
  exact (list_length.comp hl).pair (list_map hl hr)
end
end RateCut.Cert.Bundle
