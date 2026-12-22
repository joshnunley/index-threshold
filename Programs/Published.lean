import Programs.Explicit

/-! The paper uses arcs for known messages. The internal libraries use missing
    messages. Complement exactly off the diagonal before and after conversion. -/
namespace RateCut.Cert.Published
open Primrec Source Frames3
open scoped Classical
noncomputable section

def dual (G : Graph) : Graph :=
  ⟨G.D,fun i => {j | i ≠ j ∧ j ∉ G.miss i},fun _ h => h.1 rfl⟩

def flip (p : MatrixCode) : MatrixCode :=
  (p.1,(List.range p.1).map fun i => (List.range p.1).map fun j =>
    decide (¬ i = j ∧ ¬ Padding.arc p i j = true))

lemma pflip : Primrec flip := by
  have h : PrimrecRel (fun t : MatrixCode × ℕ => fun j : ℕ =>
      ¬ t.2 = j ∧ ¬ Padding.arc t.1 t.2 j = true) :=
    (Primrec.eq.comp (snd.comp fst) snd).not.and (Primrec.eq.comp
      (Padding.arc_primitive (fst.comp fst) (snd.comp fst) snd) (const true)).not
  have ht : Primrec₂ (fun p : MatrixCode => fun i : ℕ =>
      (List.range p.1).map fun j => decide (¬ i = j ∧ ¬ Padding.arc p i j = true)) :=
    list_map (list_range.comp (fst.comp fst)) h.decide
  exact fst.pair (list_map (list_range.comp fst) ht)

variable {G : Graph} {n : ℕ}

lemma dual_twice (G : Graph) : dual (dual G) = G := by
  have h : (fun i : G.D => {j : G.D | i ≠ j ∧ ¬ (i ≠ j ∧ j ∉ G.miss i)}) = G.miss := by
    ext i j
    by_cases hi : i = j
    · subst j; simp [G.loop]
    simp [hi]
  cases G
  simp only [dual]
  congr

lemma flip_ok (e : G.D ≃ Fin n) :
    flip (matrix G e) = matrix (dual G) e := by
  have rows (f : ℕ → Bool) : (List.range n).map f = List.ofFn (fun j : Fin n => f j.val) := by
    apply List.ext_getElem (by simp)
    intro k h hk
    simp
  have outer (f : ℕ → Bits) : (List.range n).map f = List.ofFn (fun j : Fin n => f j.val) := by
    apply List.ext_getElem (by simp)
    intro k h hk
    simp
  refine Prod.ext rfl ?_
  change ((List.range n).map fun i => (List.range n).map fun j =>
    decide (¬ i = j ∧ ¬ Padding.arc (matrix G e) i j = true)) = _
  rw [outer]
  apply congrArg List.ofFn
  funext i
  rw [rows]
  apply congrArg List.ofFn
  funext j
  apply decide_eq_decide.mpr
  change (¬ i.val = j.val ∧ ¬ Padding.arc (matrix G e) i.val j.val = true) ↔
    (e.symm i ≠ e.symm j ∧ e.symm j ∉ G.miss (e.symm i))
  simp [Padding.read_arc,Fin.val_inj]

def ordinary (G : Graph) (e : G.D ≃ Fin n) := matrix (dual G) e
def represents (G : Graph) (a : MatrixCode) := Padding.numbered (dual G) a

theorem no_ordinary_test {Γ : Type} [Group Γ] [IsMulTorsionFree Γ] {A : ℕ → Instance Γ}
    (hard : Hard A) (ha : DiagramCode.Input A) (exactly : Bool) {q : ℚ} (hq : 2 < q)
    {ε : ℝ} (hε : 0 < ε)
    {B : Graph → ℝ → Prop} (hb : Objective B) {p : ℕ → Prop} (hp : REPred p) :
    ¬ (∀ (G : Graph) (n : ℕ) (e : G.D ≃ Fin n), G.Promised ⌊q⌋₊ (q:ℝ) ε →
      (p (Encodable.encode (ordinary G e)) ↔ Answer B exactly (q:ℝ) G)) := by
  let f (i : ℕ) := Encodable.encode (flip (read i))
  have hf : Computable f := Computable.encode.comp (pflip.to_comp.comp read_primitive.to_comp)
  have h' : REPred (fun i => p (f i)) := by
    unfold REPred at hp ⊢
    exact hp.comp hf
  intro test
  apply CapCode.no_matrix_test hard ha exactly hq hε hb h'
  intro H k g hG
  simpa only [f,read,Encodable.encodek,Option.getD_some,flip_ok,ordinary] using
    (show p (Encodable.encode (ordinary H g)) ↔ _ from test H k g hG)

lemma flip_numbered {a : MatrixCode} (h : Padding.numbered G a) :
    Padding.numbered (dual G) (flip a) := by
  obtain ⟨k,e,rfl⟩ := h
  exact ⟨k,e,flip_ok e⟩

lemma exact_at {H : Graph} {q : ℝ} {B : Graph → ℝ → Prop} (lo : H.PMlow q)
    (hb : Objective B) : Answer B true q H ↔ B H q :=
  ⟨And.left,fun h => ⟨h,fun _ _ ht => lo.broadcast ((hb _ _).2 ht)⟩⟩

def ExactComparison (G H : Graph) (r q : ℝ) : Prop :=
  (Answer Graph.atMost true q H ↔ G.atMost r) ∧
  (Answer Fields.AnyAt true q H ↔ Fields.AnyAt G r) ∧
  (∀ (K : Type) [Field K],
    Answer (fun X => LinearAt X K) true q H ↔ LinearAt G K r)

lemma exact_comparison {H : Graph} {q r : ℝ} (lo : H.PMlow q)
    (hl : G.linear_comparison H r q) (hu : H.atMost q ↔ G.atMost r) :
    ExactComparison G H r q :=
  ⟨(exact_at lo objectives.1).trans hu,
   (exact_at lo objectives.2.1).trans hl.2.1,
   fun K _ => (exact_at lo (objectives.2.2 K)).trans (hl.1 K)⟩

theorem change_of_threshold (m : ℕ) {q : ℚ} (hq : 2 < q) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : ℕ → MatrixCode → MatrixCode, Primrec₂ F ∧
    ∀ (G : Graph) (n : ℕ) (e : G.D ≃ Fin n) (b : ℕ), 0 < b →
      ∃ H : Graph, represents H (F b (ordinary G e)) ∧
        H.PMlow (q:ℝ) ∧ H.Maximum ⌊q⌋₊ ∧ H.AllLinear ((q:ℝ)+ε) ∧
        ExactComparison G H ((m:ℝ)/b) (q:ℝ) := by
  obtain ⟨u,v,h,hc,hv,hp⟩ := CapCode.reduced q hq
  obtain ⟨w,hw⟩ := exists_nat_gt (1/ε)
  have he : 1/((w+1:ℕ):ℝ) ≤ ε := by
    push_cast
    apply (div_le_iff₀ (by positivity : 0 < (w:ℝ)+1)).mpr
    have ht := (div_lt_iff₀ hε).mp hw
    nlinarith
  refine ⟨fun b a => flip (Explicit.build m w hc b (flip a)),
    pflip.comp ((Explicit.primitive m w hc).comp fst (pflip.comp snd)),?_⟩
  intro G n e b hb
  have hi : Padding.numbered (dual G) (ordinary G e) := ⟨n,e,rfl⟩
  have hg := flip_numbered hi
  rw [dual_twice] at hg
  obtain ⟨H,out,lo,maximal,upper,lin,all⟩ := Explicit.simultaneous hg m w hb h hc he
  rw [←hp,←hv]
  exact ⟨H,flip_numbered out,lo,maximal,upper,exact_comparison lo lin all⟩
end
end RateCut.Cert.Published
