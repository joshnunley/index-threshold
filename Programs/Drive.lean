import Programs.Core
import Programs.Rounds

namespace RateCut.Cert.Fold
open Primrec
open scoped Classical
noncomputable section

def make (v w d : ℕ) (p : MatrixCode) :=
  Padding.pad d (directed 6 (Graph.count p.1 v w) p)

theorem make_primitive (v w d : ℕ) : Primrec (make v w d) :=
  Padding.primitive_pad.comp (const d)
    ((pdirected 6).comp ((Padding.count_primitive v w).comp fst) Primrec.id)

theorem make_ok {G : Graph} {p : MatrixCode} (h : Padding.numbered G p) (v w d : ℕ) :
    Padding.numbered
      ((G.board.directedThree 6 1 (Graph.count (Fintype.card G.D) v w)).shift d)
      (make v w d p) := by
  have hm : p.1 = Fintype.card G.D := by
    obtain ⟨a,f,rfl⟩ := h
    exact ((Fintype.card_congr f).trans (Fintype.card_fin a)).symm
  unfold make
  rw [hm]
  exact Padding.correct _ _ (directed_ok h _ _) d

theorem integer_codes {X : ℕ → Graph} {p : ℕ → MatrixCode} (w d : ℕ)
    (hp : Computable p) (h : ∀ i, Padding.numbered (X i) (p i)) :
    Computable (fun i => Cert.encode Padding.order
      (((X i).board.directedThree 6 1 (Graph.count (Fintype.card (X i).D) 0 w)).shift d)) :=
  Padding.computable_codes ((make_primitive 0 w d).to_comp.comp hp)
    (fun i => make_ok (h i) 0 w d)

end
end RateCut.Cert.Fold
