import LP.Operations
import LP.Presentation

/-! Primitive recursive list generation from an adjacency matrix.
    Only the search for a common scale and rank table is unbounded. -/
namespace RateCut.Cert
open Primrec

lemma pairRows_primitive {α : Type} [Primcodable α] {n : α → ℕ} {a b : α → Bits}
    (hn : Primrec n) (ha : Primrec a) (hb : Primrec b) :
    Primrec (fun x => pairRows (n x) (a x) (b x)) := by
  have x := key_primitive.comp ha
  have y := key_primitive.comp hb
  have z := key_primitive.comp (join_primitive hn ha hb)
  have t := key_primitive.comp (inter_primitive hn ha hb)
  exact double ((singleton x).pair (singleton z)) ((double z t).pair (double x y))

lemma pairs_primitive : Primrec pairs := by
  have h : Primrec₂ (fun n : ℕ => fun a =>
      (enumerate n).flatMap (fun b => pairRows n a b)) := by
    exact list_flatMap (enum_primitive.comp fst)
      (show Primrec₂ (fun p : ℕ × Bits => pairRows p.1 p.2) from
        pairRows_primitive (fst.comp fst) (snd.comp fst) snd)
  exact list_flatMap enum_primitive h

lemma edgeRow_primitive {α : Type} [Primcodable α] {n i : α → ℕ} {a : α → Bits}
    (hn : Primrec n) (hi : Primrec i) (ha : Primrec a) :
    Primrec (fun x => edgeRow (n x) (i x) (a x)) :=
  (singleton (key_primitive.comp (join_primitive hn (one_primitive.comp hn hi) ha))).pair
    (double (key_primitive.comp ha) (const 0))

lemma request_primitive : Primrec₂ request := by
  have m : Primrec (fun x : MatrixCode × ℕ =>
      edgeRow x.1.1 x.2 (x.1.2.getD x.2 [])) := edgeRow_primitive (fst.comp fst) snd
    ((list_getD []).comp (snd.comp fst) snd)
  have a : Primrec₂ (fun x : MatrixCode × ℕ => edgeRow x.1.1 x.2) :=
    edgeRow_primitive (fst.comp (fst.comp fst)) (snd.comp fst) snd
  exact list_cons.comp ((snd.comp m).pair (fst.comp m))
    (list_map (enum_primitive.comp (fst.comp fst)) a)

theorem syntax_primitive : Primrec syntaxOf := by
  have k (t) : Primrec (fun p : MatrixCode => key (all p.1 t)) :=
    key_primitive.comp (all_primitive.comp fst (const t))
  exact (k true).pair (list_cons.comp ((singleton (k false)).pair (const []))
    (list_append.comp (pairs_primitive.comp fst)
      (list_flatMap (list_range.comp fst) request_primitive)))

theorem matrix_re {X : ℕ → Graph} {p : ℕ → MatrixCode} (u v : ℕ)
    (hp : Computable p) (h : ∀ i, Agree (X i) (p i)) :
    REPred (fun i => (X i).PMupper (Goal.value u v)) :=
  semidecision u v (syntax_primitive.to_comp.comp hp) (fun i => syntax_correct (h i))

end RateCut.Cert
