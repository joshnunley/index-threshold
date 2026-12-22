import Edge.Enumeration

/-! A c.e. separator is impossible on the actual outputs under the
    stated external word-family and effectiveness hypotheses. -/
namespace RateCut.Source
open Frames3
open scoped Classical
noncomputable section

variable {Γ : Type} [Group Γ] {A : ℕ → Instance Γ}
  {enc : Graph → ℕ} {u v : ℕ} {ε : ℝ}

def output (symmetric : Bool) (w : ℕ) (hc : u.Coprime (v+1)) (a : Instance Γ) :=
  let G := a.graph
  let j := Graph.count (Fintype.card G.D) v w
  if symmetric then G.board.undirected 6 1 j u v hc
  else G.board.directedAt 6 1 j u v hc

theorem shape (a : Instance Γ) (w : ℕ) (h : 2*(v+1) < u) (hc : u.Coprime (v+1)) :
    Sym (output true w hc a) ∧
    (∀ i, ((output true w (u:=3) (v:=0) (by decide) a).miss i).ncard ≤ 4) := by
  have t := a.graph.targets u v w h hc (le_refl _)
  exact ⟨t.2.2,(a.graph.board.at_three 6 1 (Graph.count (Fintype.card a.graph.D) 0 w)).2.2.2.1⟩

variable [IsMulTorsionFree Γ]

theorem cutoff (hard : Hard A) (symmetric : Bool) (w : ℕ)
    (h : 2*(v+1) < u) (hc : u.Coprime (v+1)) (he : 1/((w+1:ℕ):ℝ) ≤ ε)
    (eff : Effective (output symmetric w hc ∘ A) enc (Goal.value u v))
    {p : ℕ → Prop} (hp : REPred p) :
    ¬ OnOutputs (output symmetric w hc ∘ A) enc (Goal.part u v) (Goal.value u v) ε p := by
  apply no_separator hard _ eff hp
  intro i
  have t := (A i).graph.targets u v w h hc he
  cases symmetric
  · exact t.1
  exact t.2.1

def Objective (B : Graph → ℝ → Prop) :=
  ∀ G r, (G.AllLinear r → B G r) ∧ (B G r → G.atMost r)

def Answer (B : Graph → ℝ → Prop) (exactly : Bool) (q : ℝ) (G : Graph) :=
  B G q ∧ (exactly = true → ∀ t, B G t → q ≤ t)

theorem no_test (hard : Hard A) (symmetric exactly : Bool) (w : ℕ)
    (h : 2*(v+1) < u) (hc : u.Coprime (v+1)) (he : 1/((w+1:ℕ):ℝ) ≤ ε)
    (eff : Effective (output symmetric w hc ∘ A) enc (Goal.value u v))
    {B : Graph → ℝ → Prop} (hb : Objective B)
    {p : ℕ → Prop} (hp : REPred p) :
    let X := output symmetric w hc ∘ A
    let q := Goal.value u v
    ¬ (∀ i, (X i).Promised (Goal.part u v) q ε →
      (p (enc (X i)) ↔ Answer B exactly q (X i))) := by
  intro X q test
  apply cutoff hard symmetric w h hc he eff hp
  intro i hi
  constructor
  · intro yes
    exact (test i hi).mpr ⟨(hb _ _).1 yes,
      fun _ t ht => hi.2.1.broadcast ((hb _ t).2 ht)⟩
  intro no acc
  exact no ((hb _ q).2 ((test i hi).mp acc).1)

theorem objectives :
    Objective Graph.atMost ∧ Objective Fields.AnyAt ∧
      ∀ (K : Type) [Field K], Objective (fun G => LinearAt G K) := by
  exact ⟨fun _ _ => ⟨fun h => Fields.lower (h ℚ),id⟩,
    fun _ _ => ⟨fun h ε he => ⟨ℚ,inferInstance,h ℚ ε he⟩,Fields.any_broadcast⟩,
    fun K _ _ _ => ⟨fun h => h K,Fields.lower⟩⟩

end
end RateCut.Source
