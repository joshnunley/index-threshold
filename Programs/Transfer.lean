import Programs.Repeated

/-! The original single-unicast constructor with arbitrary finite receiver tables.
    It differs from Source.output, which inserts extra contraction rounds. -/
namespace RateCut.Cert.Transfer
open Fraction Primrec
open scoped Classical
noncomputable section

variable {m b u v : ℕ} {A : Board} {c : Bundle.Spec}

def integer (m b n : ℕ) (c : Bundle.Spec) :=
  Bundle.output (n+2) (Bundle.padded n
    (Fold.lower m (Bundle.padded 3 (Copies.many b c))))

theorem integer_primitive (m n : ℕ) : Primrec₂ (fun b => integer m b n) :=
  Bundle.primitive.comp (const (n+2)) (Bundle.primitive_padded.comp (const n)
    ((Fold.plower m).comp (Bundle.primitive_padded.comp (const 3) Copies.primitive)))

theorem integer_ok (h : Bundle.represents A c) (m b n : ℕ) :
    Padding.numbered (A.integer m b n) (integer m b n c) :=
  Bundle.correct (Bundle.padded_ok
    (Fold.lower_ok (Bundle.padded_ok (Copies.many_ok h b) 3) m) n) (n+2)

def convert (m : ℕ) (hc : u.Coprime (v+1)) (b : ℕ) (c : Bundle.Spec) :=
  if h : Goal.rem u v = 0 then
    integer m b (Goal.part u v-3) c
  else
    Padding.pad (Goal.part u v-2)
      (CapCode.program v (penny (Nat.pos_of_ne_zero h) (Goal.small u v) (Goal.reduced hc)).toTest
        (integer m b (Goal.rem u v-1) c))

theorem primitive (m : ℕ) (hc : u.Coprime (v+1)) : Primrec₂ (convert m hc) := by
  by_cases h : Goal.rem u v = 0
  · apply (show Primrec (fun x : ℕ × Bundle.Spec =>
        integer m x.1 (Goal.part u v-3) x.2) from integer_primitive m _).of_eq
    intro x
    simp [convert,h]
  let P := (penny (Nat.pos_of_ne_zero h) (Goal.small u v) (Goal.reduced hc)).toTest
  apply (Padding.primitive_pad.comp (const (Goal.part u v-2))
    ((CapCode.primitive v P).comp (show Primrec (fun x : ℕ × Bundle.Spec =>
      integer m x.1 (Goal.rem u v-1) x.2) from integer_primitive m _))).of_eq
  intro x
  simp [convert,h,P]

theorem correct (h : Bundle.represents A c) (m b : ℕ) (hc : u.Coprime (v+1)) :
    Padding.numbered (A.universal m b u v hc) (convert m hc b c) := by
  unfold Board.universal convert
  split
  · exact integer_ok h _ _ _
  rename_i hz
  let P := (penny (Nat.pos_of_ne_zero hz) (Goal.small u v) (Goal.reduced hc)).toTest
  exact Padding.correct _ _ (CapCode.correct v P (integer_ok h m b (Goal.rem u v-1)))
    (Goal.part u v-2)

theorem encoded_comparison (h : Bundle.represents A c) (m : ℕ) (hb : 0 < b)
    (ht : 2*(v+1) < u) (hc : u.Coprime (v+1)) :
    ∃ G : Graph, Padding.numbered G (convert m hc b c) ∧
      (G.atMost (Goal.value u v) ↔ A.atMost ((m:ℝ)/b)) ∧
      (∀ r, G.atMost r → Goal.value u v ≤ r) :=
  ⟨_,correct h m b hc, A.universal_iff m b hb ht hc,
    fun _ h => A.universal_low m b ht hc h⟩

theorem codes {X : ℕ → Board} {data : ℕ → Bundle.Spec} {den : ℕ → ℕ}
    (m : ℕ) (hc : u.Coprime (v+1)) (hd : Computable data) (hb : Computable den)
    (h : ∀ i, Bundle.represents (X i) (data i)) :
    Computable (fun i => Cert.encode Padding.order ((X i).universal m (den i) u v hc)) :=
  Padding.computable_codes (p:=fun i => convert m hc (den i) (data i))
    ((primitive m hc).to_comp.comp hb hd) (fun i => correct (h i) _ _ _)

end
end RateCut.Cert.Transfer
