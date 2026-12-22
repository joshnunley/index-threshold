import LP.Recognition

/-! Existential computability at every fixed threshold up to two.
    No algorithm on arbitrary representations of a real is claimed. -/
namespace RateCut.Cert
open Source Threshold Primrec
open scoped Classical

def no_edges (p : MatrixCode) :=
  ∀ i ∈ List.range p.1, ∀ j ∈ List.range p.1, ¬ edgeAt p i j

lemma no_edges_pred : PrimrecPred no_edges := by
  apply universal (p:=fun p : MatrixCode => fun i => ∀ j ∈ List.range p.1, ¬ edgeAt p i j)
    (list_range.comp fst)
  exact universal (f:=fun x : MatrixCode × ℕ => List.range x.1.1)
    (p:=fun x j => ¬ edgeAt x.1 x.2 j) (list_range.comp (fst.comp fst))
    (edge_pred (fst.comp fst) (snd.comp fst) snd).not

lemma no_edges_iff (G : Graph) {n} (e : G.D ≃ Fin n) :
    no_edges (matrix G e) ↔ Clear G.board.game := by
  change (∀ i ∈ List.range n, ∀ j ∈ List.range n, ¬ edgeAt (matrix G e) i j) ↔ _
  simp only [row_all e,row_edge e]
  constructor
  · intro h i J _ hg
    change J = G.miss i at hg
    exact hg.trans (Set.eq_empty_iff_forall_notMem.mpr (h i))
  intro h i j
  exact Set.eq_empty_iff_forall_notMem.mp (h i _ (G.loop i) rfl) j

def low (r : ℝ) (p : MatrixCode) :=
  0 ≤ r ∧ (0 < p.1 → 1 ≤ r) ∧ no_edges p

lemma constant (P : Prop) : PrimrecPred (fun _ : MatrixCode => P) :=
  ⟨fun _ => Classical.propDecidable P,const _⟩

lemma low_pred (r : ℝ) : PrimrecPred (low r) :=
  (constant (0 ≤ r)).and ((implies (nat_lt.comp (const 0) fst)
    (constant (1 ≤ r))).and no_edges_pred)

lemma low_correct (G : Graph) {n} (e : G.D ≃ Fin n) {r : ℝ} (hr : r < 2) :
    low r (matrix G e) ↔ G.atMost r := by
  have ne : 0 < n ↔ Nonempty G.D := by
    rw [← Fintype.card_fin n,Fintype.card_congr e.symm,Fintype.card_pos_iff]
  rw [low,no_edges_iff,show G.atMost r ↔ _ from below_iff G.board.ok hr]
  change (0 ≤ r ∧ (0 < n → 1 ≤ r) ∧ _) ↔ _
  rw [ne]
  rfl

theorem small (e : Numbering) {r : ℝ} (hr : r ≤ 2)
    {B : Graph → ℝ → Prop} (b : Objective B) :
    ∃ p : ℕ → Prop, ComputablePred p ∧ ∀ G, p (encode e G) ↔ B G r := by
  have bridge (G : Graph) : G.atMost r ↔ B G r :=
    ⟨fun h => (b G r).1 ((G.all_small hr).1.mp h),(b G r).2⟩
  have decode (G) : read (encode e G) = matrix G (e G) := by simp [read,encode]
  rcases hr.eq_or_lt with h|h
  · subst r
    refine ⟨_,on_codes aligned_pred,fun G => ?_⟩
    rw [decode,recognize,bridge]
  refine ⟨_,on_codes (low_pred r),fun G => ?_⟩
  rw [decode,low_correct G _ h,bridge]

end RateCut.Cert
