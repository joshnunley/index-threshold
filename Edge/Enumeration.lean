import Edge.Count
import Edge.Group

/-! Pull back a c.e. set along a computable sequence of graph codes. The
    feasibility test only needs to be c.e. in the word index. -/
namespace RateCut.Source
open scoped Classical
noncomputable section

theorem sequential {p q : ℕ → Prop} {c : ℕ → ℕ} (hc : Computable c)
    (hp : REPred p) (hq : REPred q) : REPred (fun i => p i ∧ q (c i)) := by
  unfold REPred at hp hq
  let g (n : ℕ) (_ : Unit) := Part.assert (q (c n)) (fun _ => Part.some ())
  have hg : Partrec₂ g := hq.comp (hc.comp Computable.fst)
  apply (hp.bind hg).dom_re.of_eq
  intro i
  simp [g,Part.dom_iff_mem,Part.mem_bind_iff,Part.mem_assert_iff]

/-- An instance includes an actual group table labeling, but no assumption
    about existence of a linear code or the rank of any correction. -/
structure Instance (Γ : Type) [Group Γ] where
  L : Type
  P : Type
  Q : Type
  [fl : Fintype L]
  [fp : Fintype P]
  [fq : Fintype Q]
  D : Diagram L P Q
  l : L → Γ
  holds : D.Realizes l

attribute [instance] Instance.fl Instance.fp Instance.fq

namespace Instance
variable {Γ : Type} [Group Γ] (a : Instance Γ)

def word := a.l (a.D.lab a.D.marked)
def graph := a.D.board.unicast 5

theorem positive [IsMulTorsionFree Γ] (s : Sofic Γ) (h : a.word ≠ 1) :
    a.graph.AllLinear 6 := by
  have inf (j : ℕ) : a.l (a.D.lab a.D.marked) ^ (j+1) ≠ 1 :=
    fun e => h ((pow_eq_one_iff_left (Nat.succ_ne_zero j)).mp e)
  exact (Diagram.source s a.holds inf).1

theorem negative (h : ¬ a.D.board.atMost 6) : ¬ a.graph.atMost 6 := by
  have c := a.D.board.unicast_iff 5
  norm_num at c
  exact fun e => h (c.mp e)

end Instance

variable {Γ : Type} [Group Γ] {A : ℕ → Instance Γ}

structure Hard (A : ℕ → Instance Γ) : Prop where
  sofic : Sofic Γ
  equal : REPred (fun i => (A i).word = 1)
  undecidable : ¬ ComputablePred (fun i => (A i).word = 1)
  obstruction : ∀ i, (A i).word = 1 → ¬ (A i).D.board.atMost 6

variable {X : ℕ → Graph} {n : ℕ} {q ε : ℝ}

structure Effective (X : ℕ → Graph) (enc : Graph → ℕ) (q : ℝ) : Prop where
  codes : Computable (fun i => enc (X i))
  test : REPred (fun i => (X i).PMupper q)

def OnOutputs (X : ℕ → Graph) (enc : Graph → ℕ) (n : ℕ) (q ε : ℝ) (p : ℕ → Prop) :=
  ∀ i, Graph.Separates n q ε (fun G => p (enc G)) (X i)

theorem no_separator [IsMulTorsionFree Γ] (s : Hard A)
    (pull : ∀ i, (A i).graph.Pull (X i) 6 q ε n)
    {enc : Graph → ℕ} (eff : Effective X enc q)
    {p : ℕ → Prop} (hp : REPred p) : ¬ OnOutputs X enc n q ε p := by
  intro sep
  apply s.undecidable
  refine ComputablePred.computable_iff_re_compl_re'.mpr ⟨s.equal,?_⟩
  apply (sequential eff.codes eff.test hp).of_eq
  intro i
  obtain ⟨yes,no⟩ := pull i _ (sep i)
  exact ⟨fun ha hi => no ((A i).negative (s.obstruction i hi)) ha,
    fun hi => yes ((A i).positive s.sofic hi)⟩

end
end RateCut.Source
