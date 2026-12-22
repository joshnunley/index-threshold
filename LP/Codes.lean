import LP.Decision
import Edge.Cutoff

/-! The c.e. promise filter follows from the same matrix coding
    hypothesis as the graph predicate. No solver is assumed. -/
namespace RateCut.Cert
open Source
open scoped Classical
noncomputable section

def matrix (G : Graph) {n : ℕ} (e : G.D ≃ Fin n) : MatrixCode :=
  (n,List.ofFn (fun k => bits e (G.miss (e.symm k))))

lemma matrix_agree (G : Graph) {n : ℕ} (e : G.D ≃ Fin n) :
    Agree G (matrix G e) := by
  refine ⟨e,?_⟩
  intro i
  simp [matrix,List.getD_eq_getElem?_getD]
  exact congrArg (fun j => bits e (G.miss j)) (e.symm_apply_apply i)

def read (k : ℕ) := (Encodable.decode (α:=MatrixCode) k).getD (0,[])

theorem read_primitive : Primrec read :=
  Primrec.option_getD.comp Primrec.decode (Primrec.const _)

def Numbering := ∀ G : Graph, G.D ≃ Fin (Fintype.card G.D)
def encode (e : Numbering) (G : Graph) := Encodable.encode (matrix G (e G))

theorem effective {X : ℕ → Graph} (u v : ℕ) (e : Numbering)
    (hc : Computable (fun i => encode e (X i))) :
    Effective X (encode e) (Goal.value u v) := by
  refine ⟨hc,matrix_re u v (read_primitive.to_comp.comp hc) ?_⟩
  intro i
  simpa [read,encode] using matrix_agree (X i) (e (X i))

variable {Γ : Type} [Group Γ] [IsMulTorsionFree Γ]
    {A : ℕ → Instance Γ} {u v : ℕ} {ε : ℝ}

theorem matrix_cutoff (hard : Hard A) (symmetric : Bool) (w : ℕ)
    (h : 2*(v+1) < u) (hc : u.Coprime (v+1)) (he : 1/((w+1:ℕ):ℝ) ≤ ε)
    (e : Numbering) (codes : Computable (fun i => encode e (output symmetric w hc (A i))))
    {p : ℕ → Prop} (hp : REPred p) :
    ¬ OnOutputs (output symmetric w hc ∘ A) (encode e) (Goal.part u v) (Goal.value u v) ε p :=
  cutoff hard symmetric w h hc he (effective (X:=output symmetric w hc ∘ A) u v e codes) hp

theorem matrix_test (hard : Hard A) (symmetric exactly : Bool) (w : ℕ)
    (h : 2*(v+1) < u) (hc : u.Coprime (v+1)) (he : 1/((w+1:ℕ):ℝ) ≤ ε)
    (e : Numbering) (codes : Computable (fun i => encode e (output symmetric w hc (A i))))
    {B : Graph → ℝ → Prop} (hb : Objective B)
    {p : ℕ → Prop} (hp : REPred p) :
    let X := output symmetric w hc ∘ A
    let q := Goal.value u v
    ¬ (∀ i, (X i).Promised (Goal.part u v) q ε →
      (p (encode e (X i)) ↔ Answer B exactly q (X i))) :=
  no_test hard symmetric exactly w h hc he
    (effective (X:=output symmetric w hc ∘ A) u v e codes) hb hp

end
end RateCut.Cert
