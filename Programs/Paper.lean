import Programs.Degree
import Programs.Optima
import LP.Low
import Programs.Promise
import Programs.Strict
import Threshold.RankField

/-! The statements of the paper in its own convention. A matrix lists the known messages,
    and rates are real numbers. The only external input is the hypothesis `Force.GroupTheorem`,
    a published theorem on groups. -/

namespace RateCut.Cert.Paper
open Source Frames3 Published Rates Strict
open scoped Classical
noncomputable section

/-- The three kinds of rate, namely unrestricted, over one field and over all fields. -/
def Objectives (B : Graph → ℝ → Prop) : Prop := Covered false B

/-- The rates are those of arbitrary encoders. The first line is the definition with maps
    from a finite alphabet, and the others allow every linear encoder. -/
theorem operational (G : Graph) (r : ℝ) :
    (G.atMost r ↔ Broadcast G.board.game r) ∧
    (∀ (K : Type) [Field K], LinearAt G K r ↔ Block.Rate G.board.game K r) ∧
    (Fields.AnyAt G r ↔ ∀ ε : ℝ, 0 < ε →
      ∃ (K : Type) (_ : Field K), Block.Rate G.board.game K (r+ε)) := by
  refine ⟨Iff.rfl,fun K _ => Block.linear_iff.symm,Block.fields_iff.symm.trans ?_⟩
  constructor
  · intro h ε he
    obtain ⟨a,ha⟩ := h ε he
    exact ⟨a.carrier,a.field,ha⟩
  intro h ε he
  obtain ⟨K,f,hK⟩ := h ε he
  exact ⟨@Block.Scalar.mk K f,hK⟩

lemma answer_iff {B : Graph → ℝ → Prop} (hB : Closed B) (q : ℝ) (G : Graph) :
    Answer B true q G ↔ rate B G = q := by
  constructor
  · intro h
    exact le_antisymm (((hB G).2 q).mp h.1) (h.2 rfl _ (((hB G).2 _).mpr le_rfl))
  intro h
  exact ⟨((hB G).2 q).mpr h.le,fun _ t ht => h ▸ ((hB G).2 t).mp ht⟩

lemma linear_objective {B : Graph → ℝ → Prop} (h : Linear B) : Objectives B := .inl h

lemma floor_cast (q : ℚ) : ⌊(q:ℝ)⌋₊ = ⌊q⌋₊ := by
  rw [← Int.floor_toNat,Rat.floor_cast,Int.floor_toNat]

/-- Theorem 2. One algorithm returns both graphs for each rational target above two. -/
theorem change_of_threshold {q : ℚ} (hq : 2 < q) :
    ∃ F : Full.Input → MatrixCode × MatrixCode, Primrec F ∧
      ∀ (G : Graph) (n : ℕ) (e : G.D ≃ Fin n) (r ε : ℚ), 0 ≤ r → 0 < ε →
        ∃ H S : Graph,
          represents H (F ((r.num.toNat,r.den),ε.den,ordinary G e)).1 ∧
          represents S (F ((r.num.toNat,r.den),ε.den,ordinary G e)).2 ∧
          Sym S ∧ q ≤ Promise.polymatroid H ∧ q ≤ Promise.polymatroid S ∧
          (∀ B, Objectives B → (rate B H = q ↔ rate B G ≤ r)) ∧
          (∀ B, Linear B → (rate B S = q ↔ rate B G ≤ r)) ∧
          (rate Graph.atMost S = q → rate Graph.atMost G ≤ r) ∧
          Promise.acyclicOrder H = ⌊q⌋₊ ∧ Promise.acyclicOrder S = ⌊q⌋₊ ∧
          (∀ B, Linear B → rate B H ≤ q+ε ∧ rate B S ≤ q+ε) ∧
          (q = 3 → ∀ i, (S.miss i).ncard ≤ 4) := by
  obtain ⟨F,hF,h⟩ := Full.change_of_threshold hq
  refine ⟨F,hF,?_⟩
  intro G n e r ε hr he
  obtain ⟨H,S,hH,hS,o⟩ := h G n e r ε hr he
  refine ⟨H,S,hH,hS,o.symmetric,Promise.polymatroid_low o.lower.1,
    Promise.polymatroid_low o.lower.2,?_,?_,?_,Promise.maximum_order o.acyclic.1,
    Promise.maximum_order o.acyclic.2,?_,
    fun h => o.degree (by exact_mod_cast h)⟩
  · intro B hB
    rw [← answer_iff (covered_facts hB).2.1,← ((covered_facts hB).2.1 G).2]
    rcases hB with (rfl|⟨K,_,rfl⟩)|⟨_,rfl⟩
    · exact o.directed.2.1
    · exact o.directed.2.2 K
    exact o.directed.1
  · intro B hB
    have hc := (covered_facts (linear_objective hB)).2.1
    rw [← answer_iff hc,← (hc G).2]
    rcases hB with rfl|⟨K,_,rfl⟩
    · exact o.linear.1
    exact o.linear.2 K
  · intro h
    exact (unrestricted G).2 _ |>.mp (o.unrestricted ((answer_iff unrestricted _ _).mpr h))
  intro B hB
  obtain ⟨ho,hc,_⟩ := covered_facts (linear_objective hB)
  exact ⟨((hc H).2 _).mp ((ho H _).1 o.upper.1),((hc S).2 _).mp ((ho S _).1 o.upper.2)⟩

/-- Theorem 1 at and below two. -/
theorem decidable_to_two {q : ℚ} (hq : q ≤ 2) {B : Graph → ℝ → Prop} (hB : Objectives B) :
    ∃ p : MatrixCode → Prop, ComputablePred p ∧
      ∀ (G : Graph) (n : ℕ) (e : G.D ≃ Fin n), p (ordinary G e) ↔ rate B G ≤ q := by
  obtain ⟨ho,hc,_⟩ := covered_facts hB
  have hq' : (q:ℝ) ≤ 2 := by exact_mod_cast hq
  have bridge (G : Graph) : G.atMost q ↔ rate B G ≤ q :=
    ⟨fun h => ((hc G).2 _).mp ((ho G q).1 ((G.all_small hq').1.mp h)),
      fun h => (ho G q).2 (((hc G).2 _).mpr h)⟩
  have decide_of {t : MatrixCode → Prop} (ht : PrimrecPred t)
      (h : ∀ (G : Graph) (n : ℕ) (e : G.D ≃ Fin n), t (matrix G e) ↔ G.atMost q) :
      ∃ p : MatrixCode → Prop, ComputablePred p ∧
        ∀ (G : Graph) (n : ℕ) (e : G.D ≃ Fin n), p (ordinary G e) ↔ rate B G ≤ q := by
    refine ⟨fun a => t (Published.flip a),?_,?_⟩
    · obtain ⟨d,hd⟩ := ht
      exact ⟨fun a => d (Published.flip a),(hd.comp pflip).to_comp⟩
    intro G n e
    have hg := flip_numbered (G:=dual G) ⟨n,e,rfl⟩
    rw [dual_twice] at hg
    obtain ⟨m,f,hf⟩ := hg
    change t (Published.flip (matrix (dual G) e)) ↔ _
    rw [hf,h,bridge]
  rcases hq'.eq_or_lt with h2|h2
  · apply decide_of aligned_pred
    intro G n e
    rw [h2]
    exact recognize e
  exact decide_of (low_pred q) fun G n e => low_correct G e h2

/-- Failure of enumerability above two, for each rate, for weak comparison and for equality, on
    directed and on undirected graphs, from its failure at any one threshold on directed graphs. -/
theorem not_enumerable_of_source {r : ℚ} (hr : 0 ≤ r) (source : Separate.Inseparable r)
    (undirected : Bool) {q : ℚ} (hq : 2 < q) {B : Graph → ℝ → Prop} (hB : Objectives B) :
    (¬ ∃ p : MatrixCode → Prop, REPred p ∧ ∀ (G : Graph) (n : ℕ) (e : G.D ≃ Fin n),
      Separate.Class undirected q G → (p (ordinary G e) ↔ rate B G ≤ q)) ∧
    (¬ ∃ p : MatrixCode → Prop, REPred p ∧ ∀ (G : Graph) (n : ℕ) (e : G.D ≃ Fin n),
      Separate.Class undirected q G → (p (ordinary G e) ↔ rate B G = q)) := by
  obtain ⟨ho,hc,_⟩ := covered_facts hB
  constructor
  · rintro ⟨p,hp,h⟩
    apply Separate.not_enumerable hr source undirected false hq ho
    refine ⟨p,hp,fun G n e hG => (h G n e hG).trans ?_⟩
    rw [← (hc G).2]
    exact ⟨fun h => ⟨h,fun h => by simp at h⟩,And.left⟩
  rintro ⟨p,hp,h⟩
  apply Separate.not_enumerable hr source undirected true hq ho
  exact ⟨p,hp,fun G n e hG => (h G n e hG).trans (answer_iff hc _ _).symm⟩

/-- The same on the promise, as one statement on c.e. separators. -/
theorem no_separator_of_source {r : ℚ} (hr : 0 ≤ r) (source : Separate.Inseparable r)
    (undirected : Bool) {q : ℚ} (hq : 2 < q) {ε : ℝ} (hε : 0 < ε) :
    ¬ ∃ p : MatrixCode → Prop, REPred p ∧ ∀ (G : Graph) (n : ℕ) (e : G.D ≃ Fin n),
      Separate.Class undirected q G → Promise.Holds G q ε →
        ((∀ (K : Type) [Field K], rate (fun X => LinearAt X K) G = q) → p (ordinary G e)) ∧
        ((q:ℝ) < rate Graph.atMost G → ¬ p (ordinary G e)) := by
  rintro ⟨p,hp,h⟩
  refine Separate.no_separator hr source undirected hq hε ⟨p,hp,?_⟩
  intro G n e hc hG
  obtain ⟨yes,no⟩ := h G n e hc (Promise.holds (by rwa [floor_cast]))
  constructor
  · intro hl
    apply yes
    intro K _
    exact (answer_iff (fixed K) _ _).mp ((exact_at hG.2.1 (objectives.2.2 K)).mpr (hl K))
  intro hn
  exact no (lt_of_not_ge fun hq => hn (((unrestricted G).2 _).mpr hq))

/-- Theorem 1 above two, from the published theorem on groups alone. -/
theorem not_enumerable (group : Force.GroupTheorem) (undirected : Bool) {q : ℚ} (hq : 2 < q)
    {B : Graph → ℝ → Prop} (hB : Objectives B) :
    (¬ ∃ p : MatrixCode → Prop, REPred p ∧ ∀ (G : Graph) (n : ℕ) (e : G.D ≃ Fin n),
      Separate.Class undirected q G → (p (ordinary G e) ↔ rate B G ≤ q)) ∧
    (¬ ∃ p : MatrixCode → Prop, REPred p ∧ ∀ (G : Graph) (n : ℕ) (e : G.D ≃ Fin n),
      Separate.Class undirected q G → (p (ordinary G e) ↔ rate B G = q)) :=
  not_enumerable_of_source (r:=6) (by norm_num) (by exact_mod_cast Force.inseparable group.hard) undirected hq hB

/-- Theorem 1 above two on the promise, from the same theorem. -/
theorem no_separator (group : Force.GroupTheorem) (undirected : Bool) {q : ℚ} (hq : 2 < q)
    {ε : ℝ} (hε : 0 < ε) :
    ¬ ∃ p : MatrixCode → Prop, REPred p ∧ ∀ (G : Graph) (n : ℕ) (e : G.D ≃ Fin n),
      Separate.Class undirected q G → Promise.Holds G q ε →
        ((∀ (K : Type) [Field K], rate (fun X => LinearAt X K) G = q) → p (ordinary G e)) ∧
        ((q:ℝ) < rate Graph.atMost G → ¬ p (ordinary G e)) :=
  no_separator_of_source (r:=6) (by norm_num) (by exact_mod_cast Force.inseparable group.hard) undirected hq hε

/-- Degree at most three at the target three. -/
theorem decidable_at_three :
    ∃ weak exactly : MatrixCode → Prop, ComputablePred weak ∧ ComputablePred exactly ∧
      ∀ (G : Graph) (n : ℕ) (e : G.D ≃ Fin n), Sym G → (∀ i, (G.miss i).ncard ≤ 3) →
        ∀ B, Objectives B →
        (weak (ordinary G e) ↔ rate B G ≤ 3) ∧ (exactly (ordinary G e) ↔ rate B G = 3) := by
  have lift {t : MatrixCode → Prop} (ht : PrimrecPred t) :
      ComputablePred fun a => t (Published.flip a) := by
    obtain ⟨d,hd⟩ := ht
    exact ⟨fun a => d (Published.flip a),(hd.comp pflip).to_comp⟩
  refine ⟨_,_,lift (clique_pred 4).not,lift ((clique_pred 4).not.and (clique_pred 3)),?_⟩
  intro G n e sy small B hB
  obtain ⟨ho,hc,_⟩ := covered_facts hB
  have test := Degree.test G sy small (P:=B G)
    (fun r => (ho G r).2) (fun r => (ho G r).1)
  have hg := flip_numbered (G:=dual G) ⟨n,e,rfl⟩
  rw [dual_twice] at hg
  obtain ⟨m,f,hf⟩ := hg
  have hf' : Published.flip (ordinary G e) = matrix G f := hf
  rw [hf',clique_iff,clique_iff,← (hc G).2,← answer_iff hc]
  refine ⟨test.1.symm,test.2.symm.trans ?_⟩
  exact and_congr_right fun _ => ⟨fun h _ => h,fun h => h rfl⟩

/-- Corollary on fixed optima, from the published theorem on groups alone. The linear rate is over
    any one field, or over all fields. -/
theorem no_optimality_test (group : Force.GroupTheorem) {B : Graph → ℝ → Prop} (hB : Linear B)
    {q : ℚ} (hq : 2 < q) {ε : ℝ} (hε : 0 < ε) :
    ¬ ∃ p : MatrixCode → Prop, REPred p ∧
      ∀ (G : Graph) (n : ℕ) (e : G.D ≃ Fin n), rate Graph.atMost G = q →
        Promise.Holds G q ε → (p (ordinary G e) ↔ rate B G = rate Graph.atMost G) := by
  obtain ⟨ho,hc,_⟩ := covered_facts (linear_objective hB)
  have same {t : ℝ} {G : Graph} (h : rate Graph.atMost G = t) :
      rate B G = rate Graph.atMost G ↔ B G t := by
    rw [h,(hc G).2]
    refine ⟨le_of_eq,fun hl => le_antisymm hl ?_⟩
    rw [← h]
    exact ((unrestricted G).2 _).mp ((ho G _).2 (((hc G).2 _).mpr le_rfl))
  rintro ⟨p,hp,h⟩
  refine Separate.no_optimality_test (s:=(19:ℕ)) (by norm_num) hB
    (by exact_mod_cast Optima.no_test group hB) hq hε
    ⟨p,hp,?_⟩
  intro G n e hG hP
  have hG := (answer_iff unrestricted _ _).mp hG
  rw [← same hG]
  exact h G n e hG (Promise.holds (by rwa [floor_cast]))

/-- Corollary on strict excess, with no external input. -/
theorem strict_excess {q : ℚ} (hq : 2 < q) :
    (∀ B, Objectives B → (Tested false q B ↔ Uniform B)) ∧
      ∀ B, Linear B → (Tested true q B ↔ Uniform B) :=
  ⟨fun _ hB => Strict.strict_excess hB hq,fun _ hB => Strict.strict_excess (.inl hB) hq⟩

end
end RateCut.Cert.Paper
