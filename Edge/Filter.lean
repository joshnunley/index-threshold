import Threshold.RankUniform

/-! The promise filter after the change of threshold. Effectiveness of
    the LP test and existence of a hard source family are separate inputs. -/
namespace RateCut.Graph
open Frames3
open scoped Classical
noncomputable section

/-- Feasibility of the finite weak polymatroid inequalities at q. -/
def PMupper (G : Graph) (q : ℝ) :=
  ∃ b : Box G.D q, b.Meets G.board.game

def AllLinear (G : Graph) (r : ℝ) :=
  ∀ (K : Type) [Field K], LinearAt G K r

def Promised (G : Graph) (n : ℕ) (q ε : ℝ) :=
  G.Maximum n ∧ G.PMlow q ∧ G.PMupper q ∧ G.AllLinear (q+ε)

/-- Separate the all-fields positive case from strictly larger unrestricted
    cost on the promise. This is purely a predicate on graphs. -/
def Separates (n : ℕ) (q ε : ℝ) (accept : Graph → Prop) (G : Graph) :=
  G.Promised n q ε → (G.AllLinear q → accept G) ∧ (¬ G.atMost q → ¬ accept G)

variable {G H : Graph} {r q ε : ℝ} {n : ℕ}
    {u v : ℕ}

theorem pm_upper (h : G.atMost r) : G.PMupper r := by
  obtain ⟨L⟩ := h.possible.limit
  exact ⟨L.box,L.meets⟩

theorem filter_promise (h : H.PMlow q) (a : H.Maximum n)
    (hs : H.AllLinear (q+ε)) (p : G.linear_comparison H r q)
    (rev : H.atMost q → G.atMost r) :
    (H.PMupper q ↔ H.Promised n q ε) ∧
    (G.AllLinear r → H.PMupper q ∧ H.AllLinear q) ∧
    (¬ G.atMost r → ¬ H.atMost q) := by
  refine ⟨⟨fun hu => ⟨a,h,hu,hs⟩,fun hp => hp.2.2.1⟩,?_,mt rev⟩
  intro g
  have ht : H.AllLinear q := fun K _ => (p.1 K).mpr (g K)
  exact ⟨pm_upper (Fields.lower (ht ℚ)),ht⟩

/-- On any input, apply the original test only if a feasible box exists.
    For the symmetric graph, a promise separator need only be correct on
    this particular graph when the promise holds. -/
theorem filter_pull (h : H.PMlow q) (a : H.Maximum n)
    (hs : H.AllLinear (q+ε)) (p : G.linear_comparison H r q)
    (rev : H.atMost q → G.atMost r)
    {accept : Graph → Prop} (sep : Separates n q ε accept H) :
    (G.AllLinear r → H.PMupper q ∧ accept H) ∧
    (¬ G.atMost r → ¬ (H.PMupper q ∧ accept H)) := by
  obtain ⟨fil,yes,no⟩ := filter_promise h a hs p rev
  constructor
  · intro g
    obtain ⟨hu,hl⟩ := yes g
    exact ⟨hu,(sep (fil.mp hu)).1 hl⟩
  rintro g ⟨hu,hy⟩
  exact (sep (fil.mp hu)).2 (no g) hy

def Pull (G H : Graph) (r q ε : ℝ) (n : ℕ) :=
  ∀ accept : Graph → Prop, Separates n q ε accept H →
    (G.AllLinear r → H.PMupper q ∧ accept H) ∧
    (¬ G.atMost r → ¬ (H.PMupper q ∧ accept H))

/-- The same pair both pulls back separators and preserves the directed
    optimality comparison whenever the original unrestricted bound holds. -/
theorem input_tests (G : Graph) (m b : ℕ) (hb : 0 < b)
    (h : 2*(v+1) < u) (hc : u.Coprime (v+1)) (he : 0 < ε) :
    ∃ j : ℕ, 0 < j ∧
      let H := G.board.directedAt m b j u v hc
      let S := G.board.undirected m b j u v hc
      let q := Goal.value u v
      let n := Goal.part u v
      let r := (m:ℝ)/b
      G.Pull H r q ε n ∧ G.Pull S r q ε n ∧ Sym S ∧
      (G.atMost r → H.atMost q ∧ H.Promised n q ε ∧ G.linear_comparison H r q) := by
  obtain ⟨j,hj,⟨hl,sl,_,_,sy,hd,sd,hh,sh⟩,ha,sa,top⟩ :=
    G.threshold_pair m b hb h hc he
  refine ⟨j,hj,fun _ => filter_pull hl ha (fun K _ => (top K).1) hd hh.mp,
    fun _ => filter_pull sl sa (fun K _ => (top K).2) sd sh,sy,?_⟩
  intro p
  have hp := hh.mpr p
  exact ⟨hp,⟨ha,hl,pm_upper hp,fun K _ => (top K).1⟩,hd⟩

end
end RateCut.Graph
