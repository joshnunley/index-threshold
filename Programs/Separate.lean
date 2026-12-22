import Programs.Full
import Programs.Resolve
import Programs.Semi

/-! The failure of enumerability above two, for directed and for undirected graphs, from
    one external statement at one source threshold. A matrix lists known messages. -/

namespace RateCut.Cert.Separate
open Source Frames3 Published Semi
open scoped Classical
noncomputable section

/-! Every matrix code names a graph, so the linear programming filter is a predicate on codes. -/

def named (a : MatrixCode) : Graph :=
  ⟨Fin a.1,fun i => {j | i ≠ j ∧ ¬ Padding.arc a i.val j.val = true},fun _ h => h.1 rfl⟩

lemma flip_named (a : MatrixCode) : flip a = matrix (named a) (Equiv.refl (Fin a.1)) := by
  have listed {β : Type} (f : ℕ → β) :
      (List.range a.1).map f = List.ofFn (fun j : Fin a.1 => f j.val) := by
    apply List.ext_getElem (by simp)
    intro k h hk
    simp
  refine Prod.ext rfl ?_
  change ((List.range a.1).map fun i => (List.range a.1).map fun j =>
    decide (¬ i = j ∧ ¬ Padding.arc a i j = true)) = _
  rw [listed]
  apply congrArg List.ofFn
  funext i
  rw [listed]
  apply congrArg List.ofFn
  funext j
  apply decide_eq_decide.mpr
  change _ ↔ (i ≠ j ∧ ¬ Padding.arc a i.val j.val = true)
  rw [ne_eq,Fin.ext_iff]

lemma missing {H : Graph} {a : MatrixCode} (h : represents H a) : Padding.numbered H (flip a) := by
  have h' := flip_numbered (G:=dual H) h
  rwa [dual_twice] at h'

variable {u v : ℕ}

def feasible (u v : ℕ) (a : MatrixCode) : Prop := (named a).PMupper (Goal.value u v)

lemma feasible_iff {H : Graph} {a : MatrixCode} (h : represents H a) :
    feasible u v a ↔ H.PMupper (Goal.value u v) := by
  obtain ⟨n,e,he⟩ := missing h
  have h1 : Presents H (syntaxOf (flip a)) := by
    rw [he]
    exact syntax_correct (matrix_agree H e)
  have h2 : Presents (named a) (syntaxOf (flip a)) := by
    rw [flip_named]
    exact syntax_correct (matrix_agree (named a) _)
  exact (check h2).trans (check h1).symm

theorem feasible_re (u v : ℕ) : REPred (feasible u v) := by
  have hf : Computable fun i : ℕ => flip (read i) :=
    pflip.to_comp.comp read_primitive.to_comp
  have h := matrix_re (X:=fun i => named (read i)) u v hf (fun i => by
    rw [flip_named]
    exact matrix_agree (named (read i)) _)
  have hr (a : MatrixCode) : read (Encodable.encode a) = a := by simp [read]
  apply (pull h Computable.encode).of_eq
  intro a
  simp only [hr,feasible]

/-! The external input and the conclusion. -/

/-- No c.e. set of matrices contains each graph with all field rates at most `r` and avoids
    each graph with unrestricted rate above `r`. -/
def Inseparable (r : ℝ) : Prop :=
  ¬ ∃ p : MatrixCode → Prop, REPred p ∧ ∀ (G : Graph) (n : ℕ) (e : G.D ≃ Fin n),
    (G.AllLinear r → p (ordinary G e)) ∧ (¬ G.atMost r → ¬ p (ordinary G e))

/-- The class of all graphs, or the undirected graphs with degree at most four at three. -/
def Class (undirected : Bool) (q : ℝ) (G : Graph) : Prop :=
  undirected = true → Sym G ∧ (q = 3 → ∀ i, (G.miss i).ncard ≤ 4)

lemma linear_of_outcome {G H S : Graph} {r q ε : ℝ} {l : ℕ} (o : Full.Outcome G H S r q ε l)
    (undirected : Bool) :
    let X := if undirected then S else H
    Class undirected q X ∧ X.PMlow q ∧ X.Maximum l ∧ X.AllLinear (q+ε) ∧
      (G.AllLinear r → X.AllLinear q) ∧ (X.atMost q → G.atMost r) := by
  cases undirected
  · exact ⟨fun h => by simp at h,o.lower.1,o.acyclic.1,o.upper.1,
      fun h K _ => ((o.directed.2.2 K).mpr (h K)).1,
      fun h => o.directed.1.mp ((exact_at o.lower.1 objectives.1).mpr h)⟩
  exact ⟨fun _ => ⟨o.symmetric,o.degree⟩,o.lower.2,o.acyclic.2,o.upper.2,
    fun h K _ => ((o.linear.2 K).mpr (h K)).1,
    fun h => o.unrestricted ((exact_at o.lower.2 objectives.1).mpr h)⟩

/-- Theorem 1 above two, from the external statement at any one source threshold. -/
theorem no_separator {r : ℚ} (hr : 0 ≤ r) (source : Inseparable r) (undirected : Bool)
    {q : ℚ} (hq : 2 < q) {ε : ℝ} (hε : 0 < ε) :
    ¬ ∃ p : MatrixCode → Prop, REPred p ∧ ∀ (G : Graph) (n : ℕ) (e : G.D ≃ Fin n),
      Class undirected q G → G.Promised ⌊q⌋₊ q ε →
        (G.AllLinear q → p (ordinary G e)) ∧ (¬ G.atMost q → ¬ p (ordinary G e)) := by
  rintro ⟨p,hp,test⟩
  obtain ⟨δ,hδ,hδε⟩ := exists_rat_btwn hε
  have hδ' : 0 < δ := by exact_mod_cast hδ
  obtain ⟨u,v,h,hc,hv,_⟩ := CapCode.reduced q hq
  obtain ⟨F,hF,build⟩ := Full.change_of_threshold hq
  let code (a : MatrixCode) : MatrixCode :=
    let y := F ((r.num.toNat,r.den),δ.den,a)
    if undirected then y.2 else y.1
  have hcode : Primrec code := by
    have hy : Primrec fun a : MatrixCode => F ((r.num.toNat,r.den),δ.den,a) :=
      hF.comp ((Primrec.const _).pair ((Primrec.const _).pair Primrec.id))
    cases undirected
    · exact Prim.first hy
    exact Prim.second hy
  refine source ⟨fun a => feasible u v (code a) ∧ p (code a),
    both (pull (feasible_re u v) hcode.to_comp) (pull hp hcode.to_comp),?_⟩
  intro G n e
  obtain ⟨H,S,hH,hS,out⟩ := build G n e r δ hr hδ'
  obtain ⟨cl,lo,mx,up,yes,no⟩ := linear_of_outcome out undirected
  set X := if undirected then S else H with hX
  have hx : represents X (code (ordinary G e)) := by
    cases undirected
    · exact hH
    exact hS
  have hf : feasible u v (code (ordinary G e)) ↔ X.PMupper (q:ℝ) := by
    rw [feasible_iff hx,hv]
  have promise (hp : X.PMupper (q:ℝ)) : X.Promised ⌊q⌋₊ q ε :=
    ⟨mx,lo,hp,fun K _ => (up K).raise (by linarith)⟩
  obtain ⟨k,f,hk⟩ := hx
  have hk' : code (ordinary G e) = ordinary X f := hk
  constructor
  · intro hG
    have hl := yes hG
    have hu := Graph.pm_upper (Fields.lower (hl ℚ))
    refine ⟨hf.mpr hu,?_⟩
    rw [hk']
    exact (test X k f cl (promise hu)).1 hl
  rintro hG ⟨hu,ha⟩
  rw [hk'] at ha
  exact (test X k f cl (promise (hf.mp hu))).2 (fun h => hG (no h)) ha

/-- No objective between unrestricted and all-field linear rates has a c.e. test for
    `B(G) ≤ q` or for `B(G) = q`, even on the promise. -/
theorem no_test {r : ℚ} (hr : 0 ≤ r) (source : Inseparable r) (undirected exactly : Bool)
    {q : ℚ} (hq : 2 < q) {ε : ℝ} (hε : 0 < ε) {B : Graph → ℝ → Prop} (hb : Objective B) :
    ¬ ∃ p : MatrixCode → Prop, REPred p ∧ ∀ (G : Graph) (n : ℕ) (e : G.D ≃ Fin n),
      Class undirected q G → G.Promised ⌊q⌋₊ q ε →
        (p (ordinary G e) ↔ Answer B exactly q G) := by
  rintro ⟨p,hp,test⟩
  refine no_separator hr source undirected hq hε ⟨p,hp,?_⟩
  intro G n e hc hG
  have t := test G n e hc hG
  constructor
  · intro h
    exact t.mpr ⟨(hb _ _).1 h,fun _ s hs => hG.2.1.broadcast ((hb _ s).2 hs)⟩
  exact fun h ha => h ((hb _ _).2 (t.mp ha).1)

/-- The same without the promise. This is the form in the abstract. -/
theorem not_enumerable {r : ℚ} (hr : 0 ≤ r) (source : Inseparable r)
    (undirected exactly : Bool) {q : ℚ} (hq : 2 < q) {B : Graph → ℝ → Prop}
    (hb : Objective B) :
    ¬ ∃ p : MatrixCode → Prop, REPred p ∧ ∀ (G : Graph) (n : ℕ) (e : G.D ≃ Fin n),
      Class undirected q G → (p (ordinary G e) ↔ Answer B exactly q G) := by
  rintro ⟨p,hp,test⟩
  exact no_test hr source undirected exactly hq one_pos hb
    ⟨p,hp,fun G n e hc _ => test G n e hc⟩

/-! The external statement at six, from a family of word instances. -/

/-- No element other than the identity has finite order. -/
def TorsionFree (Γ : Type) [Group Γ] : Prop := ∀ (x : Γ) (m : ℕ), 0 < m → x^m = 1 → x = 1

theorem at_six {Γ : Type} [Group Γ] (free : TorsionFree Γ) {A : ℕ → Instance Γ}
    (hard : Hard A) (ha : DiagramCode.Input A) : Inseparable 6 := by
  rintro ⟨p,hp,test⟩
  obtain ⟨c,hc,h⟩ := ha
  have hn (i : ℕ) : Padding.numbered (A i).graph (DiagramCode.original (c i)) :=
    DiagramCode.original_ok (h i)
  let code (i : ℕ) := flip (DiagramCode.original (c i))
  have hcode : Computable code :=
    pflip.to_comp.comp (DiagramCode.original_primitive.to_comp.comp hc)
  apply hard.undecidable
  refine ComputablePred.computable_iff_re_compl_re'.mpr ⟨hard.equal,?_⟩
  apply (pull hp hcode).of_eq
  intro i
  obtain ⟨n,e,he⟩ := hn i
  have hk : code i = ordinary (A i).graph e := (congrArg Published.flip he).trans (flip_ok e)
  rw [hk]
  obtain ⟨yes,no⟩ := test (A i).graph n e
  exact ⟨fun ht hi => no ((A i).negative (hard.obstruction i hi)) ht,
    fun hi => yes (Diagram.source hard.sofic (A i).holds
      fun j e => hi (free _ _ (Nat.succ_pos j) e)).1⟩

/-! Optimality tests transfer to the directed output at every target above two. -/

theorem no_optimality_test {s : ℚ} (hs : 0 ≤ s) {B : Graph → ℝ → Prop}
    (hB : B = Fields.AnyAt ∨ ∃ (K : Type) (_ : Field K), B = fun G => LinearAt G K)
    (source : ¬ ∃ p : MatrixCode → Prop, REPred p ∧
      ∀ (G : Graph) (n : ℕ) (e : G.D ≃ Fin n), G.atMost s →
        (p (ordinary G e) ↔ B G s))
    {q : ℚ} (hq : 2 < q) {ε : ℝ} (hε : 0 < ε) :
    ¬ ∃ p : MatrixCode → Prop, REPred p ∧
      ∀ (G : Graph) (n : ℕ) (e : G.D ≃ Fin n), Answer Graph.atMost true q G →
        G.Promised ⌊q⌋₊ q ε → (p (ordinary G e) ↔ B G q) := by
  rintro ⟨p,hp,test⟩
  obtain ⟨δ,hδ,hδε⟩ := exists_rat_btwn hε
  have hδ' : 0 < δ := by exact_mod_cast hδ
  obtain ⟨F,hF,build⟩ := Full.change_of_threshold hq
  let code (a : MatrixCode) : MatrixCode := (F ((s.num.toNat,s.den),δ.den,a)).1
  have hcode : Primrec code :=
    Prim.first (hF.comp ((Primrec.const _).pair ((Primrec.const _).pair Primrec.id)))
  refine source ⟨fun a => p (code a),pull hp hcode.to_comp,?_⟩
  intro G n e hG
  obtain ⟨H,S,⟨k,f,hk⟩,_,out⟩ := build G n e s δ hs hδ'
  have hk' : code (ordinary G e) = ordinary H f := hk
  have hu : Answer Graph.atMost true q H := out.directed.1.mpr hG
  have hp' : H.Promised ⌊q⌋₊ q ε := ⟨out.acyclic.1,out.lower.1,Graph.pm_upper hu.1,
    fun K _ => (out.upper.1 K).raise (by linarith)⟩
  dsimp only
  rw [hk',test H k f hu hp']
  rcases hB with rfl|⟨K,_,rfl⟩
  · exact (exact_at out.lower.1 objectives.2.1).symm.trans out.directed.2.1
  exact (exact_at out.lower.1 (objectives.2.2 K)).symm.trans (out.directed.2.2 K)

end
end RateCut.Cert.Separate
