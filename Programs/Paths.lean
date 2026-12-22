import Programs.Action

/-! Observations on ports give labels on three joints. The square relations define one edge for
    each label, and the marked pair shows that a trivial label is impossible. -/

namespace RateCut.Force
open Finset
open scoped Classical
noncomputable section

namespace Space
variable {X : Space} {U : Fin 4 → ℕ} {L : Type} {t : Table L}

/-- One observation for each port, with the square relations. The two orientations of the unit
    over the fourth joint are the same port. -/
structure Ports (X : Space) (U : Fin 4 → ℕ) (t : Table L) (out inn : L → Fin 3 → ℕ)
    (flat : L → Fin 3 → Fin 3 → ℕ) : Prop where
  frame : X.Frame U
  one : ∀ k, inn t.e k = out t.e k
  outE : ∀ x i, X.Edge U (up i) 3 (out x i)
  innE : ∀ x k, X.Edge U 3 (up k) (inn x k)
  flatE : ∀ x i j, i ≠ j → X.Edge U (up i) (up j) (flat x i j)
  square : ∀ x y z, t.R x y z → ∀ i k m, i ≠ k → i ≠ m → k ≠ m →
    X.F {out x i,inn y k,flat z i m,flat t.e m k} ≤ 3

variable {out inn : L → Fin 3 → ℕ} {flat : L → Fin 3 → Fin 3 → ℕ}

lemma up_inj {i j : Fin 3} (h : i ≠ j) : up i ≠ up j :=
  fun e => h (Fin.castSucc_injective _ e)

variable (h : X.Ports U t out inn flat)
include h

lemma edges (z : L) (i k : Fin 3) : ∃ v, i ≠ k → ∀ m, i ≠ m → k ≠ m →
    X.Face U (up i) (up m) (up k) (flat z i m) (flat t.e m k) v := by
  by_cases hik : i = k
  · exact ⟨0,fun hn => absurd hik hn⟩
  obtain ⟨m,him,hkm⟩ := exists_third i k
  have sq := h.square z t.e z (t.right z) i k m hik him hkm
  obtain ⟨w,h1,-⟩ := crossing h.frame (h.flatE z i m him) (h.flatE t.e m k hkm.symm)
    (h.outE z i) (h.innE t.e k) (up_inj hik) (up_ne m) (by
      refine le_trans (le_of_eq (congrArg X.F ?_)) sq
      ext x
      simp only [mem_insert,mem_singleton]
      tauto)
  refine ⟨w,fun _ n hin hkn => ?_⟩
  have : n = m := by omega
  subst this
  exact h1

/-- A trivial label contradicts the independence of the marked pair. -/
theorem no_trivial {w : L} (tr : t.Trivial w) : X.F {flat t.e 0 2,flat w 0 2} < 2 := by
  choose V hV using edges h
  have path {x y z : L} (r : t.R x y z) {i k : Fin 3} (hik : i ≠ k) :
      X.Face U (up i) 3 (up k) (out x i) (inn y k) (V z i k) := by
    obtain ⟨m,him,hkm⟩ := exists_third i k
    exact same_edge h.frame (hV z i k hik m him hkm) (h.outE x i) (h.innE y k) (up_ne m)
      (h.square x y z r i k m hik him hkm)
  have lab : X.Labels U t V (out t.e) := by
    refine ⟨h.frame,?_,fun i j hij => ?_⟩
    · intro x y z r i j k hij hjk hik
      have f := (path (t.right x) hij).turn
      have g := (path (t.left y) hjk).turn
      rw [h.one] at f
      exact fourth h.frame f g (path r hik).turn
    have f := (path (t.left t.e) hij).turn
    rwa [h.one] at f
  by_contra! low
  have s := same_of_trivial lab tr (show (0:Fin 3) ≠ 1 by decide)
  have fw := hV w 0 1 (by decide) 2 (by decide) (by decide)
  have fe := hV t.e 0 1 (by decide) 2 (by decide) (by decide)
  have hi : X.F {flat t.e 0 2,flat w 0 2,flat t.e 2 1} ≤ 2 := by
    have r : X.F {V w 0 1,flat t.e 2 1} ≤ 2 := by
      linarith [X.pair_le (V w 0 1) (flat t.e 2 1),fw.ik.unit,fw.jk.unit]
    refine le_trans (rank_le ?_) r
    have hv : X.Cl {V w 0 1,flat t.e 2 1} (V w 0 1) := Cl.mem (by simp)
    have hq : X.Cl {V w 0 1,flat t.e 2 1} (flat t.e 2 1) := Cl.mem (by simp)
    have hv' := s.cl fw.ik.unit hv
    simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
    exact ⟨fe.turn.third h.frame hv' hq,fw.turn.third h.frame hv hq,hq⟩
  have e0 := h.flatE t.e 0 2 (by decide)
  have e1 := h.flatE w 0 2 (by decide)
  have full : ∀ a ∈ ({U (up 0),U (up 2)}:Finset ℕ), X.Cl {flat t.e 0 2,flat w 0 2} a := by
    apply back _ ((pair_two h.frame _ _).trans low)
    have h0 : X.Cl {U (up 0),U (up 2)} (U (up 0)) := Cl.mem (by simp)
    have h2 : X.Cl {U (up 0),U (up 2)} (U (up 2)) := Cl.mem (by simp)
    simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
    exact ⟨e0.pt h0 h2,e1.pt h0 h2⟩
  have lo : X.F {U (up 0),U (up 1),U (up 2)} ≤
      X.F {flat t.e 0 2,flat w 0 2,flat t.e 2 1} := by
    apply rank_le
    have g0 := (full (U (up 0)) (by simp)).mono
      (show _ ⊆ ({flat t.e 0 2,flat w 0 2,flat t.e 2 1}:Finset ℕ) by grind)
    have g2 := (full (U (up 2)) (by simp)).mono
      (show _ ⊆ ({flat t.e 0 2,flat w 0 2,flat t.e 2 1}:Finset ℕ) by grind)
    simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
    exact ⟨g0,(h.flatE t.e 2 1 (by decide)).far h.frame g2 (Cl.mem (by simp)),g2⟩
  rw [three h.frame (up_inj (by decide)) (up_inj (by decide)) (up_inj (by decide))] at lo
  linarith

end Space
end
end RateCut.Force
