import Programs.Above
import Programs.Halve
import Programs.Pair
import Programs.Published
import Programs.Reflect

/-! The change of threshold as one primitive recursive map. The target q is fixed. The
    source threshold, the tolerance and the graph are inputs, and one directed and one
    undirected graph are returned as adjacency matrices of known messages. -/

namespace RateCut.Cert.Full
open Source Frames3 Published
open scoped Classical
noncomputable section
variable {u v : ℕ}

/-- Numerator and denominator of the source threshold, a tolerance parameter, a matrix. -/
abbrev Input := (ℕ × ℕ) × ℕ × MatrixCode

def stem (v : ℕ) (x : Input) : MatrixCode :=
  Bundle.output 2 (Fold.loops (Graph.count (x.1.2*x.2.2.1) v x.2.1)
    (Halve.lower x.1.1 (Bundle.padded 3 (Copies.many x.1.2 (Bundle.requests x.2.2)))))

theorem count_primitive {α : Type} [Primcodable α] {n w : α → ℕ} (v : ℕ)
    (hn : Primrec n) (hw : Primrec w) : Primrec fun a => Graph.count (n a) v (w a) := by
  unfold Graph.count
  exact Prim.add (Padding.log_primitive.comp (by prim)) (Primrec.const 1)

theorem stem_primitive (v : ℕ) : Primrec (stem v) := by
  have hc : Primrec fun x : Input => Copies.many x.1.2 (Bundle.requests x.2.2) :=
    Copies.primitive.comp (by prim) (Bundle.primitive_requests.comp (by prim))
  exact Bundle.primitive.comp (Primrec.const 2) (Fold.ploops.comp
    (count_primitive v (by prim) (by prim)) (Halve.lower_primitive.comp (by prim)
      (Bundle.primitive_padded.comp (Primrec.const 3) hc)))

variable {G : Graph} {p : MatrixCode}

lemma order_eq (h : Padding.numbered G p) : p.1 = Fintype.card G.D := by
  obtain ⟨a,f,rfl⟩ := h
  exact ((Fintype.card_congr f).trans (Fintype.card_fin a)).symm

theorem stem_ok (h : Padding.numbered G p) (v m b w : ℕ) :
    Padding.numbered
      (G.board.directedThree m b (Graph.count (b*Fintype.card G.D) v w))
      (stem v ((m,b),w,p)) := by
  unfold stem
  dsimp only
  rw [order_eq h]
  exact Bundle.correct (Fold.loops_ok (Halve.lower_ok (Bundle.padded_ok
    (Copies.many_ok (Bundle.requests_ok h) b) 3) m) _) 2

/-- Both outputs in the convention for missing messages. -/
def build (hc : u.Coprime (v+1)) (x : Input) : MatrixCode × MatrixCode :=
  (Above.direct hc (stem v x),
    Above.program hc (Weave.program (Reflect.program (stem v x))))

theorem build_primitive (hc : u.Coprime (v+1)) : Primrec (build hc) :=
  ((Above.direct_primitive hc).comp (stem_primitive v)).pair
    ((Above.primitive hc).comp (Weave.primitive.comp
      (Reflect.primitive.comp (stem_primitive v))))

theorem build_ok (h : Padding.numbered G p) (hc : u.Coprime (v+1)) (m b w : ℕ) :
    let j := Graph.count (b*Fintype.card G.D) v w
    Padding.numbered (G.board.directedAt m b j u v hc) (build hc ((m,b),w,p)).1 ∧
    ∃ o, Padding.numbered (G.board.linked m b j u v hc o) (build hc ((m,b),w,p)).2 := by
  intro j
  have hs := stem_ok h v m b w
  obtain ⟨o,ho⟩ := Weave.correct (Mirror.symmetric _) (Reflect.correct hs)
  exact ⟨Above.direct_correct hs hc,o,Above.correct ho hc⟩

/-- All clauses of the change of threshold, for one pair of graphs. -/
structure Outcome (G H S : Graph) (r q ε : ℝ) (l : ℕ) : Prop where
  symmetric : Sym S
  lower : H.PMlow q ∧ S.PMlow q
  acyclic : H.Maximum l ∧ S.Maximum l
  upper : H.AllLinear (q+ε) ∧ S.AllLinear (q+ε)
  directed : ExactComparison G H r q
  linear : (Answer Fields.AnyAt true q S ↔ Fields.AnyAt G r) ∧
    ∀ (K : Type) [Field K],
      Answer (fun X => LinearAt X K) true q S ↔ LinearAt G K r
  unrestricted : Answer Graph.atMost true q S → G.atMost r
  degree : q = 3 → ∀ i, (S.miss i).ncard ≤ 4

lemma linked_degree (A : Board) (m b j : ℕ) (hc : u.Coprime (v+1))
    (o : Links.Order (Mirror.graph (A.directedThree m b j))) (hq : Goal.value u v = 3) :
    ∀ i, ((A.linked m b j u v hc o).miss i).ncard ≤ 4 := by
  have hv : (u:ℝ) = 3*((v+1:ℕ):ℝ) := by
    unfold Goal.value at hq
    rwa [div_eq_iff (by positivity)] at hq
  have hu : u = 3*(v+1) := by exact_mod_cast hv
  have h1 : v+1 = 1 := by
    have h := hc.symm
    rw [hu] at h
    exact Nat.Coprime.eq_one_of_dvd h (Dvd.intro_left 3 rfl)
  obtain rfl : v = 0 := by omega
  obtain rfl : u = 3 := by omega
  have he : A.linked m b j 3 0 hc o = Links.symmetric (A.directedThree m b j) o := by
    simp only [Board.linked,Graph.aboveTwo,Goal.rem,Goal.part,Nat.zero_add,
      Nat.reduceMod,↓reduceDIte,Nat.reduceDiv,Nat.reduceSub,Graph.shift,
      Function.iterate_zero_apply]
  rw [he]
  exact Links.four o _

theorem outcome (G : Graph) (m b w : ℕ) (hb : 0 < b) (h : 2*(v+1) < u)
    (hc : u.Coprime (v+1)) {ε : ℝ} (he : 1/((w+1:ℕ):ℝ) ≤ ε) :
    let j := Graph.count (b*Fintype.card G.D) v w
    ∀ o, Outcome G (G.board.directedAt m b j u v hc) (G.board.linked m b j u v hc o)
      ((m:ℝ)/b) (Goal.value u v) ε (Goal.part u v) := by
  intro j o
  obtain ⟨hl,_,ho,_,_,hd,_,hh,_⟩ := G.compare_pair m b j hb h hc
  obtain ⟨top,gap⟩ := Graph.count_margins (b*Fintype.card G.D) u v w he
  have top' : 3*((b:ℝ)*Fintype.card G.D/2^j) ≤ ε := by simpa [j] using top
  have gap' : Goal.value u v + 3*((b:ℝ)*Fintype.card G.D/2^j) < (Goal.part u v:ℝ)+1 := by
    simpa [j] using gap
  have up := G.pair_upper m b j hb h hc (le_refl _)
  have weak := G.pair_upper m b j hb h hc top'
  obtain ⟨sy,sl,sm,su,sc,sd⟩ := G.linked_spec m b j hb h hc o top' gap'
  exact {
    symmetric := sy
    lower := ⟨hl,sl⟩
    acyclic := ⟨Graph.maximum_of_bound ho (up ℚ).1 gap',sm⟩
    upper := ⟨fun K _ => (weak K).1,su⟩
    directed := exact_comparison hl hd hh
    linear := ⟨(exact_at sl objectives.2.1).trans sc.2.1,
      fun K _ => (exact_at sl (objectives.2.2 K)).trans (sc.1 K)⟩
    unrestricted := fun h => sd h.1
    degree := linked_degree _ m b j hc o }

/-- Change of threshold. For each rational target above two there is one primitive
    recursive map. It takes a nonnegative rational source threshold, a positive rational
    tolerance and the adjacency matrix of known messages of any finite directed graph,
    and it returns the matrices of a directed graph H and an undirected graph S. -/
theorem change_of_threshold {q : ℚ} (hq : 2 < q) :
    ∃ F : Input → MatrixCode × MatrixCode, Primrec F ∧
      ∀ (G : Graph) (n : ℕ) (e : G.D ≃ Fin n) (r ε : ℚ), 0 ≤ r → 0 < ε →
        ∃ H S : Graph,
          represents H (F ((r.num.toNat,r.den),ε.den,ordinary G e)).1 ∧
          represents S (F ((r.num.toNat,r.den),ε.den,ordinary G e)).2 ∧
          Outcome G H S r q ε ⌊q⌋₊ := by
  obtain ⟨u,v,h,hc,hv,hp⟩ := CapCode.reduced q hq
  let F (x : Input) : MatrixCode × MatrixCode :=
    let y := build hc (x.1,x.2.1,flip x.2.2)
    (flip y.1,flip y.2)
  have hF : Primrec F := by
    have hy : Primrec fun x : Input => build hc (x.1,x.2.1,flip x.2.2) :=
      (build_primitive hc).comp (Primrec.fst.pair ((Primrec.fst.comp Primrec.snd).pair
        (pflip.comp (Primrec.snd.comp Primrec.snd))))
    exact (pflip.comp (Prim.first hy)).pair (pflip.comp (Prim.second hy))
  refine ⟨F,hF,?_⟩
  intro G n e r ε hr he
  have hg := flip_numbered (G:=dual G) ⟨n,e,rfl⟩
  rw [dual_twice] at hg
  have tolerance : 1/((ε.den+1:ℕ):ℝ) ≤ (ε:ℝ) := by
    have h1 : (1:ℚ)/((ε.den+1:ℕ):ℚ) ≤ ε := by
      have hn : (1:ℚ) ≤ ε.num := by exact_mod_cast Rat.num_pos.mpr he
      have hd : (0:ℚ) < ε.den := by exact_mod_cast ε.den_pos
      calc (1:ℚ)/((ε.den+1:ℕ):ℚ) ≤ 1/ε.den := by
            apply one_div_le_one_div_of_le hd
            push_cast
            linarith
        _ ≤ ε.num/ε.den := by gcongr
        _ = ε := Rat.num_div_den ε
    have h2 := (Rat.cast_le (K:=ℝ)).mpr h1
    push_cast at h2 ⊢
    exact h2
  have source : ((r.num.toNat:ℕ):ℝ)/(r.den:ℝ) = (r:ℝ) := by
    have h1 : ((r.num.toNat:ℕ):ℤ) = r.num := Int.toNat_of_nonneg (Rat.num_nonneg.mpr hr)
    have h2 : ((r.num.toNat:ℕ):ℝ) = (r.num:ℝ) := by exact_mod_cast h1
    rw [h2]
    exact (Rat.cast_def r).symm
  obtain ⟨ho,o,so⟩ := build_ok hg hc r.num.toNat r.den ε.den
  have out := outcome G r.num.toNat r.den ε.den r.den_pos h hc tolerance o
  rw [source,hv,hp] at out
  exact ⟨_,_,flip_numbered ho,flip_numbered so,out⟩

end
end RateCut.Cert.Full
