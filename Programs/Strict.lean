import Programs.Rates
import Programs.Separate
import Programs.Words

/-! A c.e. test for strict excess at one target above two is equivalent to computability of
    the real rate. Finite codes give approximations from above in every case. -/

namespace RateCut.Cert.Strict
open Source Frames3 Published Semi Rates
open scoped Classical
noncomputable section

/-- The rate is a computable real, uniformly in the graph. On a matrix and k the algorithm
    returns a fraction s/(t+1) within 1/(k+1) of the rate. -/
def Uniform (B : Graph → ℝ → Prop) : Prop :=
  ∃ f : MatrixCode × ℕ → ℕ × ℕ, Computable f ∧
    ∀ (G : Graph) (n : ℕ) (e : G.D ≃ Fin n) (k : ℕ),
      |((f (ordinary G e,k)).1:ℝ)/(((f (ordinary G e,k)).2+1:ℕ):ℝ) - rate B G| ≤
        1/((k+1:ℕ):ℝ)

abbrev Bound := MatrixCode × ℕ × ℕ

/-- Rational strict upper bounds of the rate are c.e. -/
def Above (B : Graph → ℝ → Prop) : Prop :=
  ∃ p : Bound → Prop, REPred p ∧ ∀ (G : Graph) (n : ℕ) (e : G.D ≃ Fin n) (m b : ℕ),
    p (ordinary G e,m,b) ↔ rate B G < (m:ℝ)/((b+1:ℕ):ℝ)

/-- Rational strict lower bounds of the rate are c.e. -/
def Below (B : Graph → ℝ → Prop) : Prop :=
  ∃ p : Bound → Prop, REPred p ∧ ∀ (G : Graph) (n : ℕ) (e : G.D ≃ Fin n) (m b : ℕ),
    p (ordinary G e,m,b) ↔ (m:ℝ)/((b+1:ℕ):ℝ) < rate B G

theorem above_unrestricted : Above Graph.atMost := by
  refine ⟨fun a => ∃ w, Words.Checks a.1 a.2.1 a.2.2 w,witness ?_,?_⟩
  · exact Words.primitive (Primrec.fst.comp Primrec.fst)
      (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
      (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd
  intro G n e m b
  exact (Words.correct e).trans (below unrestricted G _).symm

abbrev Guess := (ℕ × ℕ × ℕ) × Grid.Entries × Grid.Entries

theorem above_fixed (K : Type) [Field K] : Above fun G => LinearAt G K := by
  obtain ⟨p,hp⟩ := CharP.exists K
  refine ⟨fun a => ∃ w : Guess, (0 < w.1.2.2 ∧ w.1.2.1*(a.2.2+1) < a.2.1*w.1.2.2 ∧
    (w.1.1 = 1 ∨ (p = 0 ∧ w.1.1 ≠ 0))) ∧
      Grid.Checks a.1 p w.1.1 w.1.2.1 w.1.2.2 w.2.1 w.2.2,witness ?_,?_⟩
  · have hc : Primrec fun t : Bound × Guess => t.2.1.1 := by prim
    have hl : Primrec fun t : Bound × Guess => t.2.1.2.1 := by prim
    have hk : Primrec fun t : Bound × Guess => t.2.1.2.2 := by prim
    refine Prim.conj ?_ (Grid.primitive (by prim) (Primrec.const p) hc hl hk (by prim) (by prim))
    exact Prim.conj (Prim.lt (Primrec.const 0) hk) (Prim.conj (by prim)
      (Prim.disj (Prim.eq hc (Primrec.const 1)) (Prim.conj (Prim.eq (Primrec.const p)
        (Primrec.const 0)) (Prim.ne hc (Primrec.const 0)))))
  intro G n e m b
  refine Iff.trans ?_ ((Solid.fixed K p m b).symm.trans (below (fixed K) G _).symm)
  constructor
  · rintro ⟨⟨⟨c,l,k⟩,C,R⟩,⟨hk,hl,hc⟩,h⟩
    exact ⟨c,l,k,hk,hl,hc,(Grid.correct e).mp ⟨C,R,h⟩⟩
  rintro ⟨c,l,k,hk,hl,hc,h⟩
  obtain ⟨C,R,h⟩ := (Grid.correct e).mpr h
  exact ⟨⟨⟨c,l,k⟩,C,R⟩,⟨hk,hl,hc⟩,h⟩

theorem above_linear : Above Fields.AnyAt := by
  refine ⟨fun a => ∃ w : Guess, (2 ≤ w.1.1 ∧ 0 < w.1.2.2 ∧
    w.1.2.1*(a.2.2+1) < a.2.1*w.1.2.2) ∧
      Grid.Checks a.1 w.1.1 1 w.1.2.1 w.1.2.2 w.2.1 w.2.2,witness ?_,?_⟩
  · have hp : Primrec fun t : Bound × Guess => t.2.1.1 := by prim
    have hl : Primrec fun t : Bound × Guess => t.2.1.2.1 := by prim
    have hk : Primrec fun t : Bound × Guess => t.2.1.2.2 := by prim
    refine Prim.conj ?_ (Grid.primitive (by prim) hp (Primrec.const 1) hl hk (by prim) (by prim))
    exact Prim.conj (Prim.le (Primrec.const 2) hp) (Prim.conj (Prim.lt (Primrec.const 0) hk)
      (by prim))
  intro G n e m b
  refine Iff.trans ?_ ((Solid.linear m b).symm.trans (below linear G _).symm)
  constructor
  · rintro ⟨⟨⟨p,l,k⟩,C,R⟩,⟨hp,hk,hl⟩,h⟩
    exact ⟨p,l,k,hp,hk,hl,(Grid.correct e).mp ⟨C,R,h⟩⟩
  rintro ⟨p,l,k,hp,hk,hl,h⟩
  obtain ⟨C,R,h⟩ := (Grid.correct e).mpr h
  exact ⟨⟨⟨p,l,k⟩,C,R⟩,⟨hp,hk,hl⟩,h⟩

/-! Searching both sides in parallel. Every code is first replaced by the matrix of a graph. -/

def clean (a : MatrixCode) : MatrixCode := Published.flip (Published.flip a)

lemma clean_eq (a : MatrixCode) :
    clean a = ordinary (Separate.named a) (Equiv.refl (Fin a.1)) := by
  exact (congrArg Published.flip (Separate.flip_named a)).trans
    (flip_ok (G:=Separate.named a) (Equiv.refl (Fin a.1)))

lemma clean_ordinary {G : Graph} {n : ℕ} (e : G.D ≃ Fin n) :
    clean (ordinary G e) = ordinary G e := by
  have h : Published.flip (ordinary G e) = matrix (dual (dual G)) e := flip_ok (G:=dual G) e
  have h2 : Published.flip (matrix (dual (dual G)) e) = matrix (dual (dual (dual G))) e :=
    flip_ok (G:=dual (dual G)) e
  rw [clean,h,h2]
  change matrix (dual (dual (dual G))) e = matrix (dual G) e
  have h3 := dual_twice (dual G)
  refine Prod.ext rfl ?_
  apply congrArg List.ofFn
  funext i
  apply congrArg List.ofFn
  funext j
  apply decide_eq_decide.mpr
  change (e.symm i ≠ e.symm j ∧ ¬ (e.symm i ≠ e.symm j ∧
    ¬ (e.symm i ≠ e.symm j ∧ e.symm j ∉ G.miss (e.symm i)))) ↔
      (e.symm i ≠ e.symm j ∧ e.symm j ∉ G.miss (e.symm i))
  tauto

theorem uniform_of_sides {B : Graph → ℝ → Prop} (hb : Closed B) (ha : Above B) (hl : Below B) :
    Uniform B := by
  obtain ⟨p,hp,pa⟩ := ha
  obtain ⟨r,hr,ra⟩ := hl
  let Q (a : MatrixCode × ℕ) (m : ℕ) : Prop :=
    (m = 0 ∨ r (clean a.1,m,a.2)) ∧ p (clean a.1,m+2,a.2)
  have hclean : Primrec clean := pflip.comp pflip
  have hQ : REPred fun t : (MatrixCode × ℕ) × ℕ => Q t.1 t.2 := by
    have code : Primrec fun t : (MatrixCode × ℕ) × ℕ => clean t.1.1 :=
      hclean.comp (Primrec.fst.comp Primrec.fst)
    have hk : Primrec fun t : (MatrixCode × ℕ) × ℕ => t.1.2 := by prim
    have h2 : REPred fun t : (MatrixCode × ℕ) × ℕ => p (clean t.1.1,t.2+2,t.1.2) :=
      pull hp (code.pair (Primrec.pair (by prim) hk)).to_comp
    have h1 : REPred fun t : (MatrixCode × ℕ) × ℕ => t.2 = 0 ∨ r (clean t.1.1,t.2,t.1.2) :=
      either (Prim.eq Primrec.snd (Primrec.const 0))
        (pull hr (code.pair (Primrec.pair Primrec.snd hk)).to_comp)
    exact both h1 h2
  have spec (G : Graph) (n : ℕ) (e : G.D ≃ Fin n) (k m : ℕ) :
      Q (ordinary G e,k) m ↔ (m = 0 ∨ (m:ℝ)/((k+1:ℕ):ℝ) < rate B G) ∧
        rate B G < ((m+2:ℕ):ℝ)/((k+1:ℕ):ℝ) := by
    simp only [Q,clean_ordinary,pa,ra]
  have total (a : MatrixCode × ℕ) : ∃ m, Q a m := by
    obtain ⟨a,k⟩ := a
    set G := Separate.named a
    have hk : (0:ℝ) < ((k+1:ℕ):ℝ) := by positivity
    have hG : 0 ≤ rate B G := (hb G).1
    have hq (m) : Q (a,k) m ↔ Q (ordinary G (Equiv.refl (Fin a.1)),k) m := by
      simp only [Q]
      rw [clean_ordinary (G:=G) (Equiv.refl (Fin a.1)),clean_eq]
    let y := rate B G * ((k+1:ℕ):ℝ)
    have hy : 0 ≤ y := mul_nonneg hG hk.le
    refine ⟨⌈y⌉₊-1,(hq _).mpr ((spec _ _ _ _ _).mpr ⟨?_,?_⟩)⟩
    · by_cases h0 : ⌈y⌉₊ - 1 = 0
      · exact .inl h0
      refine .inr ?_
      rw [div_lt_iff₀ hk]
      exact Nat.lt_ceil.mp (show ⌈y⌉₊ - 1 < ⌈y⌉₊ by omega)
    rw [lt_div_iff₀ hk]
    have h1 := Nat.le_ceil y
    have h2 : (⌈y⌉₊:ℝ) < ((⌈y⌉₊-1+2:ℕ):ℝ) := by exact_mod_cast (by omega : ⌈y⌉₊ < ⌈y⌉₊-1+2)
    exact h1.trans_lt h2
  obtain ⟨f,hf,hs⟩ := select hQ total
  refine ⟨fun a => (f a+1,a.2),(Computable.succ.comp hf).pair Computable.snd,?_⟩
  intro G n e k
  obtain ⟨lo,hi⟩ := (spec G n e k _).mp (hs (ordinary G e,k))
  dsimp only
  have hk : (0:ℝ) < ((k+1:ℕ):ℝ) := by positivity
  have hG : 0 ≤ rate B G := (hb G).1
  generalize f (ordinary G e,k) = m at lo hi ⊢
  have lo' : (m:ℝ)/((k+1:ℕ):ℝ) ≤ rate B G := by
    rcases lo with rfl|h
    · simpa using hG
    exact h.le
  have e1 : ((m+1:ℕ):ℝ)/((k+1:ℕ):ℝ) = (m:ℝ)/((k+1:ℕ):ℝ) + 1/((k+1:ℕ):ℝ) := by
    rw [← add_div]; norm_cast
  have e2 : ((m+2:ℕ):ℝ)/((k+1:ℕ):ℝ) = (m:ℝ)/((k+1:ℕ):ℝ) + 1/((k+1:ℕ):ℝ) + 1/((k+1:ℕ):ℝ) := by
    rw [← add_div,← add_div]; push_cast; ring_nf
  rw [abs_le]
  constructor <;> linarith

/-- The fraction z exceeds the bound by more than 1/(k+1), compared by integers. -/
def exceeds (t : (Bound × ℕ) × ℕ × ℕ) : Bool :=
  decide ((t.1.1.2.1*(t.1.2+1)+(t.1.1.2.2+1))*(t.2.2+1) <
    t.2.1*((t.1.1.2.2+1)*(t.1.2+1)))

lemma exceeds_primitive : Primrec exceeds := Prim.truth (by prim)

lemma exceeds_iff (a : MatrixCode) (m b k : ℕ) (z : ℕ × ℕ) :
    exceeds (((a,m,b),k),z) = true ↔
      (m:ℝ)/((b+1:ℕ):ℝ) + 1/((k+1:ℕ):ℝ) < (z.1:ℝ)/((z.2+1:ℕ):ℝ) := by
  rw [exceeds,decide_eq_true_eq,div_add_div _ _ (by positivity) (by positivity),
    div_lt_div_iff₀ (by positivity) (by positivity)]
  norm_cast
  rw [mul_one]

/-- A computable real gives a c.e. test for each strict rational lower bound. -/
theorem below_of_uniform {B : Graph → ℝ → Prop} (h : Uniform B) : Below B := by
  obtain ⟨f,hf,hs⟩ := h
  let R (a : Bound) (k : ℕ) : Bool := exceeds ((a,k),f (a.1,k))
  have hR : Computable₂ R := exceeds_primitive.to_comp.comp
    (Computable.id.pair (hf.comp ((Computable.fst.comp Computable.fst).pair Computable.snd)))
  refine ⟨fun a => ∃ k, R a k = true,Semi.search hR,?_⟩
  intro G n e m b
  have hb : (0:ℝ) < ((b+1:ℕ):ℝ) := by positivity
  have key (k : ℕ) := exceeds_iff (ordinary G e) m b k (f (ordinary G e,k))
  constructor
  · rintro ⟨k,hk⟩
    have h1 := (key k).mp hk
    have h2 := (abs_le.mp (hs G n e k)).2
    linarith
  intro hr
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt (show 0 < (rate B G - (m:ℝ)/((b+1:ℕ):ℝ))/2 by linarith)
  refine ⟨k,(key k).mpr ?_⟩
  have h2 := (abs_le.mp (hs G n e k)).1
  push_cast at hk h2 ⊢
  linarith

/-! Moving one test at the target q to every rational threshold. -/

/-- The rate with codes over one field, or over all fields. -/
def Linear (B : Graph → ℝ → Prop) : Prop :=
  B = Fields.AnyAt ∨ ∃ (K : Type) (_ : Field K), B = fun G => LinearAt G K

/-- Unrestricted rates are covered on directed graphs, linear rates on both classes. -/
def Covered (undirected : Bool) (B : Graph → ℝ → Prop) : Prop :=
  Linear B ∨ (undirected = false ∧ B = Graph.atMost)

lemma covered_facts {undirected : Bool} {B : Graph → ℝ → Prop} (h : Covered undirected B) :
    Objective B ∧ Closed B ∧ Above B := by
  rcases h with (rfl|⟨K,_,rfl⟩)|⟨_,rfl⟩
  · exact ⟨objectives.2.1,linear,above_linear⟩
  · exact ⟨objectives.2.2 K,fixed K,above_fixed K⟩
  exact ⟨objectives.1,unrestricted,above_unrestricted⟩

/-- A c.e. test for strict excess at the one target q, on the class with this flag. -/
def Tested (undirected : Bool) (q : ℚ) (B : Graph → ℝ → Prop) : Prop :=
  ∃ p : MatrixCode → Prop, REPred p ∧ ∀ (G : Graph) (n : ℕ) (e : G.D ≃ Fin n),
    Separate.Class undirected q G → (p (ordinary G e) ↔ (q:ℝ) < rate B G)

theorem below_of_test {undirected : Bool} {B : Graph → ℝ → Prop} (hB : Covered undirected B)
    {q : ℚ} (hq : 2 < q) (h : Tested undirected q B) : Below B := by
  obtain ⟨p,hp,test⟩ := h
  obtain ⟨hb,hc,_⟩ := covered_facts hB
  obtain ⟨u,v,hu,co,hv,_⟩ := CapCode.reduced q hq
  let code (a : Bound) : MatrixCode :=
    let y := Full.build co ((a.2.1,a.2.2+1),0,Published.flip a.1)
    Published.flip (if undirected then y.2 else y.1)
  have hcode : Primrec code := by
    have hy : Primrec fun a : Bound =>
        Full.build co ((a.2.1,a.2.2+1),0,Published.flip a.1) := by
      refine (Full.build_primitive co).comp (Primrec.pair (by prim)
        ((Primrec.const 0).pair (pflip.comp Primrec.fst)))
    cases undirected
    · exact pflip.comp (Prim.first hy)
    exact pflip.comp (Prim.second hy)
  refine ⟨fun a => p (code a),pull hp hcode.to_comp,?_⟩
  intro G n e m b
  have hg := flip_numbered (G:=dual G) ⟨n,e,rfl⟩
  rw [dual_twice] at hg
  obtain ⟨ho,o,so⟩ := Full.build_ok hg co m (b+1) 0
  have out := Full.outcome G m (b+1) 0 (Nat.succ_pos b) hu co (ε:=1) (by norm_num) o
  rw [hv] at out
  set H := G.board.directedAt m (b+1) (Graph.count ((b+1)*Fintype.card G.D) v 0) u v co
  set S := G.board.linked m (b+1) (Graph.count ((b+1)*Fintype.card G.D) v 0) u v co o
  let X := if undirected then S else H
  have cl : Separate.Class undirected q X := by
    cases undirected
    · exact fun h => by simp at h
    exact fun _ => ⟨out.symmetric,out.degree⟩
  have low : X.PMlow q := by
    cases undirected
    · exact out.lower.1
    exact out.lower.2
  have moves : Answer B true q X ↔ B G ((m:ℝ)/((b+1:ℕ):ℝ)) := by
    cases undirected
    · rcases hB with (rfl|⟨K,_,rfl⟩)|⟨_,rfl⟩
      · exact out.directed.2.1
      · exact out.directed.2.2 K
      exact out.directed.1
    rcases hB with (rfl|⟨K,_,rfl⟩)|⟨h,_⟩
    · exact out.linear.1
    · exact out.linear.2 K
    simp at h
  have hx : represents X (code (ordinary G e,m,b)) := by
    cases undirected
    · exact flip_numbered ho
    exact flip_numbered so
  obtain ⟨k,g,hk⟩ := hx
  have hk' : code (ordinary G e,m,b) = ordinary X g := hk
  change p (code (ordinary G e,m,b)) ↔ _
  rw [hk',test X k g cl,← not_le,← not_le,← (hc X).2,← (hc G).2,← exact_at low hb,moves]

/-- One c.e. test for strict excess at any rational target above two is equivalent to uniform
    computability of the rate on all directed graphs. For the linear rates it suffices to test
    undirected graphs, with degree at most four at the target three. -/
theorem strict_excess {undirected : Bool} {B : Graph → ℝ → Prop} (hB : Covered undirected B)
    {q : ℚ} (hq : 2 < q) : Tested undirected q B ↔ Uniform B := by
  obtain ⟨_,hc,ha⟩ := covered_facts hB
  constructor
  · exact fun h => uniform_of_sides hc ha (below_of_test hB hq h)
  intro h
  obtain ⟨p,hp,hs⟩ := below_of_uniform h
  obtain ⟨u,v,_,_,hv,_⟩ := CapCode.reduced q hq
  refine ⟨fun a => p (a,u,v),pull hp (Primrec.id.pair (Primrec.const (u,v))).to_comp,?_⟩
  intro G n e _
  change p (ordinary G e,u,v) ↔ _
  rw [hs,← hv]
  rfl

end
end RateCut.Cert.Strict
