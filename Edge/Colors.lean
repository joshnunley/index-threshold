import Edge.Small

/-! From finite disjoint color assignments to field-uniform rank bounds. -/
namespace RateCut.Graph
open Frames3 Matrix
open scoped Classical
noncomputable section

/-- Each message uses w different slots among n. Every missing edge has disjoint slots. -/
def Colors (G : Graph) (w n : ℕ) :=
  ∃ c : G.D → Fin w ↪ Fin n, ∀ i j, j ∈ G.miss i → ∀ s t, c i s ≠ c j t

variable {G : Graph} {w n : ℕ} {r : ℝ}

theorem Colors.fit (p : G.Colors w n) (K : Type) [Field K] :
    Nonempty (Fitting G (Fin n) (Fin w) K) := by
  obtain ⟨c,h⟩ := p
  let X (i : G.D) : Matrix (Fin n) (Fin w) K :=
    Matrix.of fun a t => if a = c i t then 1 else 0
  let Y (i : G.D) : Matrix (Fin w) (Fin n) K :=
    Matrix.of fun t a => if c i t = a then 1 else 0
  have elem (i j s t) : (Y i * X j) s t = if c i s = c j t then 1 else 0 := by
    simp [X,Y,Matrix.mul_apply]
  refine ⟨⟨X,Y,?_,?_⟩⟩
  · intro i
    have hi : Y i * X i = 1 := by
      ext s t
      simp only [elem,Matrix.one_apply,(c i).injective.eq_iff]
    rw [hi,Matrix.det_one]
    exact isUnit_one
  intro i j hj
  ext s t
  rw [elem,ite_eq_right (h i j hj s t)]
  rfl

theorem Colors.rate (p : G.Colors w n) (hw : 0 < w) (hn : (n:ℝ) ≤ r*w)
    (K : Type) [Field K] : LinearAt G K r := by
  intro ε he
  refine ⟨Fin n,Fin w,inferInstance,inferInstance,inferInstance,by simpa,?_,p.fit K⟩
  simp only [Fintype.card_fin]
  exact hn.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right he.le) (by positivity))

theorem Colors.of_simple (c : G.D → Fin n) (h : ∀ i j, j ∈ G.miss i → c i ≠ c j) :
    G.Colors 1 n := by
  let u (i : G.D) : Fin 1 ↪ Fin n := ⟨fun _ => c i,fun _ _ _ => Subsingleton.elim _ _⟩
  exact ⟨u,fun i j hj _ _ => h i j hj⟩

theorem Colors.of_sets (s : G.D → Finset (Fin n)) (hw : ∀ i, w ≤ (s i).card)
    (h : ∀ i j, j ∈ G.miss i → Disjoint (s i) (s j)) :
    G.Colors w n := by
  let e (i) := Classical.choice <| Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin w) ≤ Fintype.card (s i) by simpa using hw i)
  let c (i) : Fin w ↪ Fin n := ⟨fun t => (e i t).1,
    fun _ _ he => (e i).injective (Subtype.ext he)⟩
  refine ⟨c,?_⟩
  intro i j hj t u he
  have hit : c i t ∈ s i := (e i t).property
  rw [he] at hit
  exact Finset.disjoint_left.mp (h i j hj) hit (e j u).property

end
end RateCut.Graph
