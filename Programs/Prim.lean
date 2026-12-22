import Programs.Bundle

/-! Closure rules for primitive recursion in applied form, and a tactic that chains them. -/

namespace RateCut.Cert.Prim
open scoped Classical

section
variable {α β γ σ : Type} [Primcodable α] [Primcodable β] [Primcodable γ] [Primcodable σ]

theorem first {f : α → β × γ} (h : Primrec f) : Primrec fun a => (f a).1 := Primrec.fst.comp h
theorem second {f : α → β × γ} (h : Primrec f) : Primrec fun a => (f a).2 := Primrec.snd.comp h
theorem same : Primrec fun a : α => a := Primrec.id
theorem add {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) : Primrec fun a => f a + g a :=
  Primrec.nat_add.comp hf hg
theorem mul {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) : Primrec fun a => f a * g a :=
  Primrec.nat_mul.comp hf hg
theorem sub {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) : Primrec fun a => f a - g a :=
  Primrec.nat_sub.comp hf hg
theorem mod {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) : Primrec fun a => f a % g a :=
  Primrec.nat_mod.comp hf hg
theorem div {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) : Primrec fun a => f a / g a :=
  Primrec.nat_div.comp hf hg
theorem opposite {f : α → Bool} (hf : Primrec f) : Primrec fun a => !(f a) := Primrec.not.comp hf
theorem cons {f : α → β} {g : α → List β} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => f a :: g a := Primrec.list_cons.comp hf hg
theorem append {f g : α → List β} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => f a ++ g a := Primrec.list_append.comp hf hg
theorem range {f : α → ℕ} (hf : Primrec f) : Primrec fun a => List.range (f a) :=
  Primrec.list_range.comp hf
theorem length {f : α → List β} (hf : Primrec f) : Primrec fun a => (f a).length :=
  Primrec.list_length.comp hf
theorem dedup {_ : DecidableEq β} {f : α → List β} (hf : Primrec f) : Primrec fun a => (f a).dedup :=
  Bundle.unique.comp hf
theorem getD {f : α → List β} {g : α → ℕ} {d : β} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => (f a).getD (g a) d := (Primrec.list_getD d).comp hf hg
theorem map {f : α → List β} {g : α → β → γ} (hf : Primrec f)
    (hg : Primrec fun t : α × β => g t.1 t.2) : Primrec fun a => (f a).map (g a) :=
  Primrec.list_map hf hg
theorem flatMap {f : α → List β} {g : α → β → List γ} (hf : Primrec f)
    (hg : Primrec fun t : α × β => g t.1 t.2) : Primrec fun a => (f a).flatMap (g a) :=
  Primrec.list_flatMap hf hg
theorem idxOf {_ : DecidableEq β} {f : α → β} {g : α → List β} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => (g a).idxOf (f a) := Primrec.list_idxOf.comp hf hg
theorem filter {f : α → List β} {p : α → β → Bool} (hf : Primrec f)
    (hp : Primrec fun t : α × β => p t.1 t.2) : Primrec fun a => (f a).filter (p a) := by
  have h : Primrec fun a => (f a).flatMap fun b => if p a b = true then [b] else [] :=
    flatMap hf (Primrec.ite (Primrec.eq.comp hp (Primrec.const true))
      (cons Primrec.snd (Primrec.const [])) (Primrec.const []))
  apply h.of_eq
  intro a
  generalize f a = l
  induction l with
  | nil => rfl
  | cons b l ih => cases hb : p a b <;> simp [hb,ih]
theorem iter {f : α → ℕ} {g : α → β} {h : α → β → β} (hf : Primrec f) (hg : Primrec g)
    (hh : Primrec fun t : α × β => h t.1 t.2) : Primrec fun a => (h a)^[f a] (g a) :=
  Primrec.nat_iterate hf hg hh
theorem ite {p : α → Prop} {_ : DecidablePred p} {f g : α → β} (hp : PrimrecPred p) (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => if p a then f a else g a := Primrec.ite hp hf hg
theorem truth {p : α → Prop} {_ : DecidablePred p} (hp : PrimrecPred p) : Primrec fun a => decide (p a) := hp.decide
theorem eq {f g : α → β} (hf : Primrec f) (hg : Primrec g) : PrimrecPred fun a => f a = g a :=
  Primrec.eq.comp hf hg
theorem le {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) : PrimrecPred fun a => f a ≤ g a :=
  Primrec.nat_le.comp hf hg
theorem lt {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) : PrimrecPred fun a => f a < g a :=
  Primrec.nat_lt.comp hf hg
theorem mem {f : α → β} {g : α → List β} (hf : Primrec f) (hg : Primrec g) :
    PrimrecPred fun a => f a ∈ g a := Bundle.contains hf hg
theorem conj {p q : α → Prop} (hp : PrimrecPred p) (hq : PrimrecPred q) :
    PrimrecPred fun a => p a ∧ q a := hp.and hq
theorem disj {p q : α → Prop} (hp : PrimrecPred p) (hq : PrimrecPred q) :
    PrimrecPred fun a => p a ∨ q a := hp.or hq
theorem neg {p : α → Prop} (hp : PrimrecPred p) : PrimrecPred fun a => ¬ p a := hp.not
theorem ne {f g : α → β} (hf : Primrec f) (hg : Primrec g) : PrimrecPred fun a => f a ≠ g a :=
  (eq hf hg).not
theorem all {f : α → List β} {p : α → β → Prop} (hf : Primrec f)
    (hp : PrimrecPred fun t : α × β => p t.1 t.2) : PrimrecPred fun a => ∀ j ∈ f a, p a j :=
  universal hf hp
theorem imp {p q : α → Prop} (hp : PrimrecPred p) (hq : PrimrecPred q) :
    PrimrecPred fun a => p a → q a := implies hp hq
theorem sum {f : α → List ℕ} (hf : Primrec f) : Primrec fun a => (f a).sum := by
  apply (Primrec.list_foldr hf (Primrec.const 0) (h:=fun _ (b : ℕ × ℕ) => b.1+b.2)
    (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))).of_eq
  intro a
  rfl
theorem pow {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) : Primrec fun a => f a ^ g a :=
  (Primrec₂.unpaired'.mp Nat.Primrec.pow).comp hf hg
theorem arc {p : α → MatrixCode} {i j : α → ℕ} (hp : Primrec p) (hi : Primrec i)
    (hj : Primrec j) : Primrec fun a => Padding.arc (p a) (i a) (j a) :=
  Padding.arc_primitive hp hi hj
end

/-- Apply closure rules until every goal is closed. -/
syntax "prim" : tactic
macro_rules
  | `(tactic| prim) => `(tactic| repeat' first
      | with_reducible assumption
      | with_reducible exact Primrec.const _
      | with_reducible exact same
      | with_reducible apply first
      | with_reducible apply second
      | with_reducible apply Primrec.pair
      | with_reducible apply add
      | with_reducible apply mul
      | with_reducible apply sub
      | with_reducible apply mod
      | with_reducible apply div
      | with_reducible apply Prim.opposite
      | with_reducible apply cons
      | with_reducible apply append
      | with_reducible apply range
      | with_reducible apply length
      | with_reducible apply dedup
      | with_reducible apply getD
      | with_reducible apply map
      | with_reducible apply flatMap
      | with_reducible apply idxOf
      | with_reducible apply filter
      | with_reducible apply Prim.ite
      | with_reducible apply Prim.truth
      | with_reducible apply Prim.arc
      | with_reducible apply Prim.sum
      | with_reducible apply Prim.pow
      | with_reducible apply Prim.eq
      | with_reducible apply Prim.le
      | with_reducible apply Prim.lt
      | with_reducible apply Prim.mem
      | with_reducible apply conj
      | with_reducible apply disj
      | with_reducible apply neg
      | with_reducible apply Prim.ne
      | with_reducible apply Prim.all
      | with_reducible apply Prim.imp)

example : Primrec fun t : ℕ × List ℕ => 2*t.1 := by prim
example : Primrec fun t : ℕ × List ℕ => (t.2,t.1+3) := by prim
example : PrimrecPred fun t : ℕ × List ℕ => t.1 ≤ 2*t.1 := by prim
example : Primrec fun t : ℕ × List ℕ => decide (t.1 ≤ 2*t.1) := by prim
example : Primrec fun t : ℕ × List ℕ => t.2.map fun x => [x+1,3] := by prim
example : Primrec fun t : ℕ × List ℕ =>
    t.2.map fun x => if x = t.1 ∨ ¬ x ∈ t.2 then [x+1,3] else [] := by prim
example : PrimrecPred fun t : ℕ × List ℕ => ∀ j ∈ t.2, j = 3 → ¬ j = t.1 → j < t.2.sum := by prim

end RateCut.Cert.Prim
