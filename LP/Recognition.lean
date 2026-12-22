import LP.Alignment
import Edge.Small

/-! Correctness of the mask test at two, including empty graphs. -/
namespace RateCut.Cert
open Threshold
open scoped Classical

variable {G : Graph} {n : ℕ} (e : G.D ≃ Fin n)

theorem row_all {P : ℕ → Prop} :
    (∀ j ∈ List.range n, P j) ↔ (∀ i : G.D, P (e i).val) := by
  constructor
  · exact fun h i => h _ (List.mem_range.mpr (e i).isLt)
  intro h j hj
  simpa using h (e.symm ⟨j,List.mem_range.mp hj⟩)

theorem row_edge (i j : G.D) :
    edgeAt (matrix G e) (e i).val (e j).val ↔ j ∈ G.miss i := by
  have he : (matrix G e).2.getD (e i).val [] = bits e (G.miss i) := by
    simp [matrix,List.getD_eq_getElem?_getD]
  unfold edgeAt marked
  rw [he,entry,e.symm_apply_apply,decide_eq_true_eq]

theorem row_mark (j : G.D) (A) : marked (bits e A) (e j).val ↔ j ∈ A := by
  unfold marked
  rw [entry,e.symm_apply_apply,decide_eq_true_eq]

def ValidMask (G : Graph) (i : G.D) (A : Set G.D) :=
  i ∈ A ∧ (∀ j ∈ G.miss i, j ∉ A) ∧
    ∀ k, (∀ j ∈ G.miss k, j ∈ A) ∨ (∀ j ∈ G.miss k, j ∉ A)

lemma fits (i) (A) : good (matrix G e) (e i).val (bits e A) ↔ ValidMask G i A := by
  unfold good uniform ValidMask
  change (marked _ _ ∧ (∀ j ∈ List.range n, _) ∧ ∀ j ∈ List.range n,
    (∀ k ∈ List.range n, _) ∨ ∀ k ∈ List.range n, _) ↔ _
  simp only [row_all e,row_mark e,row_edge e]

theorem cuts_iff (G : Graph) :
    (∀ i, ∃ A, ValidMask G i A) ↔ Aligned G.board.game := by
  constructor
  · intro h
    choose A ha using h
    let c (j : G.D) := {i | j ∈ A i}
    refine ⟨c,?_⟩
    intro k J _ hj
    change J = G.miss k at hj
    subst J
    constructor
    · intro i hi j hj
      ext x
      change i ∈ A x ↔ j ∈ A x
      rcases (ha x).2.2 k with a|a
      · exact iff_of_true (a _ hi) (a _ hj)
      exact iff_of_false (a _ hi) (a _ hj)
    intro i hi hki
    have hmem : k ∈ c k := (ha k).1
    rw [hki] at hmem
    exact (ha k).2.1 i hi hmem
  rintro ⟨c,hc⟩ i
  have h (k) := hc k _ (G.loop k) rfl
  refine ⟨{j | c j = c i},rfl,fun j hj he => (h i).2 j hj (Eq.symm he),?_⟩
  intro k
  by_cases ex : ∃ j ∈ G.miss k, c j = c i
  · obtain ⟨j,hj,he⟩ := ex
    exact Or.inl (fun t ht => ((h k).1 t ht j hj).trans he)
  exact Or.inr (fun j hj he => ex ⟨j,hj,he⟩)

theorem recognize : aligned (matrix G e) ↔ G.atMost 2 := by
  rw [show G.atMost 2 ↔ Aligned G.board.game from aligned_iff G.board.ok,← cuts_iff]
  change (∀ i ∈ List.range n, ∃ b ∈ enumerate n, good (matrix G e) i b) ↔ _
  rw [row_all e]
  apply forall_congr'
  intro i
  constructor
  · rintro ⟨b,hb,h⟩
    obtain ⟨A,rfl⟩ := (all_masks e b).mp hb
    exact ⟨_,(fits e i A).mp h⟩
  rintro ⟨A,h⟩
  exact ⟨_,(all_masks e _).mpr ⟨A,rfl⟩,(fits e i A).mpr h⟩

end RateCut.Cert
