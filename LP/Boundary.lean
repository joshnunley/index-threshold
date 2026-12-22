import LP.Cliques

/-! The two decidable comparisons at three under just the finite
    coloring hypotheses, and their simultaneous objective coverage. -/
namespace RateCut.Cert
open Source

def ColorInputs (G : Graph) :=
  (¬ G.Clique 4 → G.ThreePaint) ∧ (¬ G.Clique 3 → G.SparsePaint)

theorem degree_test (e : Numbering) :
    ∃ weak exactAt : ℕ → Prop, ComputablePred weak ∧ ComputablePred exactAt ∧
      ∀ G, ColorInputs G → ∀ B, Objective B →
        (weak (encode e G) ↔ B G 3) ∧
          (exactAt (encode e G) ↔ (B G 3 ∧ ∀ t, B G t → 3 ≤ t)) := by
  refine ⟨_,_,on_codes (clique_pred 4).not,
    on_codes ((clique_pred 4).not.and (clique_pred 3)),?_⟩
  intro G colors B h
  have test := Graph.test_of_colors colors.1 colors.2 (P:=B G)
    (fun r => (h G r).2) (fun r => (h G r).1)
  have decode : read (encode e G) = matrix G (e G) := by simp [read,encode]
  simp only [decode,clique_iff]
  exact ⟨test.1.symm,test.2.symm⟩

end RateCut.Cert
