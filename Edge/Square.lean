import Edge.Ports

/-! One ranked correction per square, with arbitrary orientations of all four ports. -/
namespace RateCut.Source.Diagram
open Mark Equiv
open scoped Classical
noncomputable section

variable {L P Q I K : Type} [Field K] {D : Diagram L P Q} {σ : L → Perm I}
variable [Fintype L] [Fintype P] {z : Data L P I K} (hz : Good z D σ)

def left (D : Diagram L P Q) (σ : L → Perm I) (q : Q) :=
  D.gain σ (D.node q 0) (D.x q) * D.gain σ (D.node q 1) (D.y q)

def right (D : Diagram L P Q) (σ : L → Perm I) (q : Q) :=
  D.gain σ (D.node q 0) (D.u q) * D.gain σ (D.node q 3) (D.v q)

def tag (D : Diagram L P Q) (σ : L → Perm I) (K : Type) [Field K] (q : Q) :
    Form L P I K := (D.coeff σ K (D.node q 2) (D.v q)).comp (LinearMap.proj (mask (D.v q)))

omit [Fintype L] [Fintype P] in
lemma away {s : P} {i j k : Node} {q : Q}
    (h : Joins (D.a s) (D.b s) (D.node q i) (D.node q j))
    (hi : i ≠ k) (hj : j ≠ k) :
    D.coeff σ K (D.node q k) s = 0 := by
  apply coeff_off
  intro ht
  have ni := (D.node q).injective.ne hi
  have nj := (D.node q).injective.ne hj
  unfold touches at ht
  unfold Joins at h
  grind

variable [Fintype I]

omit [Fintype L] [Fintype P] in
lemma cancel_term (q : Q) (s : P) (h : Quiet z (D.fromSquare q))
    (res : act K (D.left σ q) (D.tag σ K q z) = act K (D.right σ q) (D.tag σ K q z)) :
    let c (i) := D.coeff σ K (D.node q i) s (z (mask s))
    c 0 + act K (D.gain σ (D.node q 0) (D.x q)) (c 1) +
      act K (D.left σ q) (c 2) + act K (D.gain σ (D.node q 0) (D.u q)) (c 3) = 0 := by
  dsimp only
  by_cases hx : s = D.x q
  · subst s
    rw [away (k:=2) (D.xedge q) (by decide) (by decide),
      away (k:=3) (D.xedge q) (by decide) (by decide),
      LinearMap.zero_apply]
    simp only [LinearMap.map_zero,add_zero]
    exact cancel (D.xedge q) _
  by_cases hy : s = D.y q
  · subst s
    rw [away (k:=0) (D.yedge q) (by decide) (by decide),
      away (k:=3) (D.yedge q) (by decide) (by decide),
      LinearMap.zero_apply,LinearMap.map_zero,zero_add,add_zero,left,product,
      LinearMap.comp_apply,← map_add,cancel (D.yedge q),map_zero]
  by_cases hu : s = D.u q
  · subst s
    rw [away (k:=1) (D.uedge q) (by decide) (by decide),
      away (k:=2) (D.uedge q) (by decide) (by decide),
      LinearMap.zero_apply]
    simp only [LinearMap.map_zero,add_zero]
    exact cancel (D.uedge q) _
  by_cases hv : s = D.v q
  · subst s
    change act K (D.left σ q) (D.coeff σ K (D.node q 2) (D.v q) (z (mask (D.v q)))) = _ at res
    rw [away (k:=0) (D.vedge q) (by decide) (by decide),
      away (k:=1) (D.vedge q) (by decide) (by decide),
      LinearMap.zero_apply,map_zero,zero_add,zero_add,res,add_comm,
      right,product,LinearMap.comp_apply,← map_add]
    change act K _ (_ + act K _ (D.coeff σ K (D.node q 2) (D.v q) (z (mask (D.v q))))) = 0
    rw [cancel (D.vedge q),map_zero]
  rw [h (mask s) ⟨hx,hy,hu,hv⟩]
  simp

include hz in
theorem square (q : Q) (h : Quiet z (D.fromSquare q))
    (res : act K (D.left σ q) (D.tag σ K q z) = act K (D.right σ q) (D.tag σ K q z)) :
    z (out 0) = 0 := by
  have eq (i) : z (out (D.node q i)) =
      ∑ s, D.coeff σ K (D.node q i) s (z (mask s)) := by
    rw [hz.output,Finset.sum_eq_zero (fun u _ => h (datum _ u) trivial),zero_add]
  have vanish : z (out (D.node q 0)) +
      act K (D.gain σ (D.node q 0) (D.x q)) (z (out (D.node q 1))) +
      act K (D.left σ q) (z (out (D.node q 2))) +
      act K (D.gain σ (D.node q 0) (D.u q)) (z (out (D.node q 3))) = 0 := by
    simp only [eq,map_sum,← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun s _ => cancel_term q s h res
  obtain ⟨i,hi⟩ := (D.node q).surjective 0
  have zero (j) (hn : j ≠ i) : z (out (D.node q j)) = 0 :=
    h _ (show D.node q j ≠ 0 from fun he => hn ((D.node q).injective (he.trans hi.symm)))
  rw [← hi]
  fin_cases i
  · rw [zero 1 (by decide),zero 2 (by decide),zero 3 (by decide)] at vanish
    simpa using vanish
  · rw [zero 0 (by decide),zero 2 (by decide),zero 3 (by decide)] at vanish
    exact act_inj _ _ (by simpa using vanish)
  · rw [zero 0 (by decide),zero 1 (by decide),zero 3 (by decide)] at vanish
    exact act_inj _ _ (by simpa using vanish)
  rw [zero 0 (by decide),zero 1 (by decide),zero 2 (by decide)] at vanish
  exact act_inj _ _ (by simpa using vanish)

end
end RateCut.Source.Diagram
