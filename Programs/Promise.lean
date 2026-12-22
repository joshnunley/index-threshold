import Programs.Rates

/-! The two graph parameters in the promise of Theorem 1, in the paper's own terms. One is the
    maximum order of an induced acyclic subgraph of the graph of known messages. The other is the
    polymatroid lower bound as a real number. -/

namespace RateCut.Cert.Promise
open Source Frames3 Rates
open scoped Classical
noncomputable section

variable {G : Graph} {S T : Set G.D} {n : ℕ}

/-- Receiver i knows message j. -/
def Knows (G : Graph) (i j : G.D) : Prop := i ≠ j ∧ j ∉ G.miss i

/-- The subgraph induced on S has no directed cycle. A known pair in both directions is one. -/
def Acyclic (G : Graph) (S : Set G.D) : Prop :=
  ∀ i, ¬ Relation.TransGen (fun a b => a ∈ S ∧ b ∈ S ∧ Knows G a b) i i

theorem Acyclic.mono (h : Acyclic G T) (hs : S ⊆ T) : Acyclic G S := fun i c =>
  h i (Relation.TransGen.mono (fun _ _ e => ⟨hs e.1,hs e.2.1,e.2.2⟩) i i c)

theorem level (p : G.Ordered S) :
    ∃ f : G.D → ℕ, ∀ a ∈ S, ∀ b ∈ S, Knows G a b → f a < f b := by
  induction p with
  | empty => exact ⟨fun _ => 0,by simp⟩
  | @add S i h _ ih =>
    obtain ⟨f,hf⟩ := ih
    have hi : i ∉ S := fun hi => G.loop i (h hi)
    let m := Finset.univ.sup f
    refine ⟨fun a => if a = i then m+1 else f a,fun a ha b hb e => ?_⟩
    have ha' : a ≠ i := by
      rintro rfl
      rcases hb with rfl | hb
      · exact e.1 rfl
      · exact e.2 (h hb)
    dsimp only
    rw [ite_eq_right ha']
    split_ifs with hb'
    · exact Nat.lt_succ_of_le (Finset.le_sup (f:=f) (Finset.mem_univ a))
    exact hf a (ha.resolve_left ha') b (hb.resolve_left hb') e

theorem ordered_iff : G.Ordered S ↔ Acyclic G S := by
  constructor
  · intro p i c
    obtain ⟨f,hf⟩ := level p
    have up {a b : G.D} (c : Relation.TransGen
        (fun a b => a ∈ S ∧ b ∈ S ∧ Knows G a b) a b) : f a < f b := by
      induction c with
      | single e => exact hf _ e.1 _ e.2.1 e.2.2
      | tail _ e ih => exact ih.trans (hf _ e.1 _ e.2.1 e.2.2)
    exact lt_irrefl _ (up c)
  intro h
  obtain ⟨n,hn⟩ : ∃ n, S.ncard = n := ⟨_,rfl⟩
  induction n generalizing S with
  | zero =>
    rw [Set.ncard_eq_zero] at hn
    subst hn
    exact .empty
  | succ n ih =>
    let R (a b : G.D) := Relation.TransGen (fun a b => a ∈ S ∧ b ∈ S ∧ Knows G a b) b a
    have : IsTrans G.D R := ⟨fun _ _ _ p q => q.trans p⟩
    have : Std.Irrefl R := ⟨h⟩
    have hne : S.Nonempty := by
      rw [← Set.ncard_pos]
      omega
    obtain ⟨m,hm,least⟩ := (Finite.wellFounded_of_trans_of_irrefl R).has_min S hne
    have p := ih (S:=S \ {m}) (h.mono Set.sdiff_subset) (by
      rw [Set.ncard_sdiff_singleton_of_mem hm]
      omega)
    have := Graph.Ordered.add m (fun j hj => by
      by_contra hk
      exact least j hj.1 (.single ⟨hm,hj.1,fun e => hj.2 e.symm,hk⟩)) p
    rwa [Set.insert_sdiff_singleton,Set.insert_eq_of_mem hm] at this

/-- The maximum order of an induced acyclic subgraph. -/
def acyclicOrder (G : Graph) : ℕ := sSup {k | ∃ S : Set G.D, Acyclic G S ∧ S.ncard = k}

theorem maximum_order (h : G.Maximum n) : acyclicOrder G = n := by
  obtain ⟨⟨S,hS,hn⟩,top⟩ := h
  have hg : IsGreatest {k | ∃ S : Set G.D, Acyclic G S ∧ S.ncard = k} n :=
    ⟨⟨S,ordered_iff.mp hS,hn⟩,fun k ⟨T,hT,hk⟩ => hk ▸ top T (ordered_iff.mpr hT)⟩
  exact hg.csSup_eq

/-- The least total rank of a normalized monotone submodular function with increments at most
    one that satisfies every request. -/
def polymatroid (G : Graph) : ℝ := sInf {r | ∃ b : Box G.D r, b.Meets G.board.game}

/-- Counting messages satisfies every request. -/
def countBox (G : Graph) : Box G.D (Fintype.card G.D) where
  g A := A.ncard
  zero := by simp
  mono h := by exact_mod_cast Set.ncard_le_ncard h (Set.toFinite _)
  sub A B := by exact_mod_cast (Set.ncard_union_add_ncard_inter A B).le
  add i A := by exact_mod_cast Set.ncard_insert_le i A
  bound := by simp [Set.ncard_univ]

theorem countBox_meets (G : Graph) : (countBox G).Meets G.board.game := by
  intro i J hi _
  change ((insert i J).ncard : ℝ) = J.ncard + 1
  exact_mod_cast Set.ncard_insert_of_notMem hi (Set.toFinite _)

theorem polymatroid_low {q : ℝ} (h : G.PMlow q) : q ≤ polymatroid G :=
  le_csInf ⟨_,countBox G,countBox_meets G⟩ fun r ⟨b,hb⟩ => h r b hb

theorem low_polymatroid {q : ℝ} (h : q ≤ polymatroid G) : G.PMlow q := by
  intro r b hb
  refine h.trans (csInf_le ⟨0,?_⟩ ⟨b,hb⟩)
  rintro s ⟨c,_⟩
  exact (c.pos _).trans c.bound

/-- The promise of Theorem 1. -/
def Holds (G : Graph) (q ε : ℝ) : Prop :=
  acyclicOrder G = ⌊q⌋₊ ∧ polymatroid G = q ∧ q ≤ rate Graph.atMost G ∧
    ∀ (K : Type) [Field K], rate Graph.atMost G ≤ rate (fun X => LinearAt X K) G ∧
      rate (fun X => LinearAt X K) G ≤ q+ε

theorem holds {q ε : ℝ} (h : G.Promised ⌊q⌋₊ q ε) : Holds G q ε := by
  obtain ⟨m,low,⟨b,hb⟩,up⟩ := h
  refine ⟨maximum_order m,le_antisymm (csInf_le ⟨0,?_⟩ ⟨b,hb⟩) (polymatroid_low low),?_,?_⟩
  · rintro s ⟨c,_⟩
    exact (c.pos _).trans c.bound
  · exact low.broadcast (((unrestricted G).2 _).mpr le_rfl)
  intro K _
  exact ⟨((unrestricted G).2 _).mp (Fields.lower (((fixed K G).2 _).mpr le_rfl)),
    ((fixed K G).2 _).mp (up K)⟩

end
end RateCut.Cert.Promise
