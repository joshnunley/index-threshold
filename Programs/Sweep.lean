import Programs.Relate

namespace RateCut.Cert.CapCode
open Fraction Palette
open scoped Classical
noncomputable section

variable {n m : ℕ} {G : Graph}

lemma link (P : Test) (e : G.D ≃ Fin m) (x y : Wire G.D n P) :
    rule P (shade P x) (shade P y)
      (decide (coord e (pos P x) = coord e (pos P y)))
      (Padding.arc (matrix G e) (coord e (pos P x)) (coord e (pos P y))) ↔
      y ∈ ((Site.scheme G n).attach P).miss x := by
  rcases x with (x|⟨k,i⟩) <;> rcases y with (y|⟨l,j⟩)
  · refine (sites e x y).trans ?_
    change y ∈ Site.miss G n x ↔
      (Sum.inl y : Wire G.D n P) ∈ Sum.inl '' Site.miss G n x
    simp
  · change False ↔ (Sum.inr (l,j) : Wire G.D n P) ∈ Sum.inl '' Site.miss G n x
    simp
  · change P.rule (st y ∈ Site.list (tg k) ∧ ((si (st y)).isSome = true →
        decide (coord e (ti k) = coord e (si y)) = true)) (fun _ => False) i ↔
      P.rule ((Sum.inl y : Wire G.D n P) ∈ Sum.inl '' Site.list k)
        (fun z => (Sum.inl y : Wire G.D n P) = Sum.inr (k,z)) i
    rw [groups e k y]
    simp
  change P.rule False (fun z =>
      (tg l = tg k ∧ decide (coord e (ti k) = coord e (ti l)) = true) ∧ j = z) i ↔
    P.rule ((Sum.inr (l,j) : Wire G.D n P) ∈ Sum.inl '' Site.list k)
      (fun z => (Sum.inr (l,j) : Wire G.D n P) = Sum.inr (k,z)) i
  simp_rw [tags e k l]
  simp

def program (n : ℕ) (P : Test) := emit (live (n:=n) P) (rule P)

theorem primitive (n : ℕ) (P : Test) : Primrec (program n P) :=
  Palette.primitive _ _

theorem correct (n : ℕ) (P : Test) {p : MatrixCode} (h : Padding.numbered G p) :
    Padding.numbered ((Site.scheme G n).attach P) (program n P p) := by
  obtain ⟨m,e,rfl⟩ := h
  exact coded (live (n:=n) P) (rule P) (G:=G) (H:=(Site.scheme G n).attach P)
    e (shade P) (pos P) (inj P) (loc P) (fixed P) (per_vertex P) (link P e)
end
end RateCut.Cert.CapCode
