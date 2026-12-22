import Programs.Transfer

/-! The directed simultaneous comparison at a specified tolerance.
    The chosen count depends only on the ordinary matrix size and integers. -/
namespace RateCut.Cert.Explicit
open Primrec Fraction
open scoped Classical
noncomputable section

def stem (m v w b : ℕ) (p : MatrixCode) :=
  Bundle.output 2 (Fold.loops (Graph.count (b*p.1) v w)
    (Fold.lower m (Bundle.padded 3 (Copies.many b (Bundle.requests p)))))

theorem pstem (m v w : ℕ) : Primrec₂ (stem m v w) :=
  Bundle.primitive.comp (const 2) (Fold.ploops.comp
    ((Padding.count_primitive v w).comp (nat_mul.comp fst (fst.comp snd)))
    ((Fold.plower m).comp (Bundle.primitive_padded.comp (const 3)
      (Copies.primitive.comp fst (Bundle.primitive_requests.comp snd)))))

variable {u v b : ℕ} {G : Graph} {p : MatrixCode}

theorem stem_ok (h : Padding.numbered G p) (m v w b : ℕ) :
    Padding.numbered
      (G.board.directedThree m b (Graph.count (b*Fintype.card G.D) v w)) (stem m v w b p) := by
  have hp : p.1 = Fintype.card G.D := by
    obtain ⟨a,f,rfl⟩ := h
    exact ((Fintype.card_congr f).trans (Fintype.card_fin a)).symm
  unfold stem
  rw [hp]
  exact Bundle.correct (Fold.loops_ok (Fold.lower_ok (Bundle.padded_ok
    (Copies.many_ok (Bundle.requests_ok h) b) 3) m) _) 2

def build (m w : ℕ) (hc : u.Coprime (v+1)) (b : ℕ) (p : MatrixCode) :=
  if h : Goal.rem u v = 0 then Padding.pad (Goal.part u v-3) (stem m v w b p)
  else
    Padding.pad (Goal.part u v-2)
      (CapCode.program v (penny (Nat.pos_of_ne_zero h) (Goal.small u v) (Goal.reduced hc)).toTest
        (Padding.pad (Goal.rem u v-1) (stem m v w b p)))

theorem primitive (m w : ℕ) (hc : u.Coprime (v+1)) : Primrec₂ (build m w hc) := by
  have hs : Primrec (fun t : ℕ × MatrixCode => stem m v w t.1 t.2) := pstem _ _ _
  by_cases h : Goal.rem u v = 0
  · apply (Padding.primitive_pad.comp (const (Goal.part u v-3)) hs).of_eq
    intro t
    simp [build,h]
  let P := (penny (Nat.pos_of_ne_zero h) (Goal.small u v) (Goal.reduced hc)).toTest
  apply (Padding.primitive_pad.comp (const (Goal.part u v-2))
    ((CapCode.primitive v P).comp (Padding.primitive_pad.comp (const (Goal.rem u v-1)) hs))).of_eq
  intro t
  simp [build,h,P]

theorem build_ok (h : Padding.numbered G p) (m b w : ℕ) (hc : u.Coprime (v+1)) :
    Padding.numbered (G.board.directedAt m b (Graph.count (b*Fintype.card G.D) v w) u v hc)
      (build m w hc b p) := by
  unfold Board.directedAt Graph.directAbove build
  split
  · exact Padding.correct _ _ (stem_ok h m v w b) _
  rename_i hz
  let P := (penny (Nat.pos_of_ne_zero hz) (Goal.small u v) (Goal.reduced hc)).toTest
  exact Padding.correct _ _ (CapCode.correct v P
    (Padding.correct _ _ (stem_ok h m v w b) (Goal.rem u v-1))) _

/-- One matrix, all fields, weak unrestricted transfer and both promises.
The weak upper polymatroid test is not asserted for every output. -/
theorem simultaneous (hG : Padding.numbered G p) (m w : ℕ) (hb : 0 < b)
    (ht : 2*(v+1) < u) (hc : u.Coprime (v+1)) {ε : ℝ} (he : 1/((w+1:ℕ):ℝ) ≤ ε) :
    let q := Goal.value u v
    let r := (m:ℝ)/b
    ∃ H : Graph, Padding.numbered H (build m w hc b p) ∧
      H.PMlow q ∧ H.Maximum (Goal.part u v) ∧ H.AllLinear (q+ε) ∧
      G.linear_comparison H r q ∧ (H.atMost q ↔ G.atMost r) := by
  intro q r
  let j := Graph.count (b*Fintype.card G.D) v w
  obtain ⟨hl,_,ho,_,_,hd,_,hh,_⟩ := G.compare_pair m b j hb ht hc
  obtain ⟨top,gap⟩ := Graph.count_margins (b*Fintype.card G.D) u v w he
  have up := G.pair_upper m b j hb ht hc (le_refl _)
  have weak := G.pair_upper m b j hb ht hc (by simpa [j] using top :
    3*((b:ℝ)*Fintype.card G.D/2^j) ≤ ε)
  have hmax := Graph.maximum_of_bound ho (up ℚ).1 (by simpa [j] using gap)
  exact ⟨_,build_ok hG m b w hc,hl,hmax,fun K _ => (weak K).1,hd,hh⟩

end
end RateCut.Cert.Explicit
