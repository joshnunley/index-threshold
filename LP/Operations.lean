import LP.Syntax

/-! Primitive recursiveness of Boolean masks and subset enumeration. -/
namespace RateCut.Cert
open Primrec

variable {α β : Type} [Primcodable α] [Primcodable β]

lemma singleton {a : α → β} (ha : Primrec a) :
    Primrec (fun x => [a x]) := list_cons.comp ha (const [])

lemma double {a b : α → β} (ha : Primrec a) (hb : Primrec b) :
    Primrec (fun x => [a x,b x]) := list_cons.comp ha (singleton hb)

lemma enum_primitive : Primrec enumerate := by
  let h (_ : ℕ) (p : ℕ × List Bits) := p.2.flatMap (fun x => [false::x,true::x])
  have ph : Primrec₂ h := list_flatMap (snd.comp snd)
    (show Primrec₂ (fun (_ : ℕ × ℕ × List Bits) x => [false::x,true::x]) from
      double (list_cons.comp (const false) snd) (list_cons.comp (const true) snd))
  have hp := (nat_rec (const ([[]] : List Bits)) ph).comp (const 0) (Primrec.id)
  apply hp.of_eq
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [enumerate]
    exact congrArg (fun l : List Bits => l.flatMap (fun x => [false::x,true::x])) ih

lemma key_primitive : Primrec key := nat_add.comp Primrec.encode (const 1)

lemma one_primitive : Primrec₂ one :=
  list_map (list_range.comp fst) (show Primrec₂
    (fun a : ℕ × ℕ => fun i => decide (i = a.2)) from
      Primrec.eq.decide.comp snd (snd.comp fst))

lemma all_primitive : Primrec₂ all :=
  list_map (list_range.comp fst) (show Primrec₂
    (fun a : ℕ × Bool => fun _ : ℕ => a.2) from snd.comp fst)

lemma combine {n : α → ℕ} {a b : α → Bits} {op : Bool → Bool → Bool}
    (hn : Primrec n) (ha : Primrec a) (hb : Primrec b) (ho : Primrec₂ op) :
    Primrec (fun x => (List.range (n x)).map
      (fun i => op (field (a x) i) (field (b x) i))) :=
  list_map (list_range.comp hn)
    (show Primrec₂ (fun x : α => fun i => op (field (a x) i) (field (b x) i)) from
      ho.comp ((list_getD false).comp (ha.comp fst) snd)
        ((list_getD false).comp (hb.comp fst) snd))

lemma join_primitive {n : α → ℕ} {a b : α → Bits}
    (hn : Primrec n) (ha : Primrec a) (hb : Primrec b) :
    Primrec (fun x => join (n x) (a x) (b x)) := combine hn ha hb Primrec.or

lemma inter_primitive {n : α → ℕ} {a b : α → Bits}
    (hn : Primrec n) (ha : Primrec a) (hb : Primrec b) :
    Primrec (fun x => inter (n x) (a x) (b x)) := combine hn ha hb Primrec.and

end RateCut.Cert
