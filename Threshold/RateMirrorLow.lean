import Threshold.RateThreeBox

/-! An unrestricted limiting broadcast on the symmetric graph implies a directed one. -/

namespace RateCut
open Finset Function
open scoped Classical
noncomputable section

namespace Mirror
variable {G : Graph} {I : Type} {r : ℝ}

open Label
variable {f : Box (Place G.D) 3} (h : Bound3 f (miss G))

include h

lemma pushY (i : G.D) (b : Bool) {A : Set (Place G.D)}
    (hi : old i ∈ A) (hc : pt i c ∈ A) (ho : pt i (o b) ∈ A) :
    f.g (insert (pt i (y b)) A) = f.g A := by
  have hx : f.g (insert (pt i (x b)) A) = f.g A := by
    refine h.project (i:=pt i c) (j:=old i) (k:=pt i v) ?_ ?_ ?_ ?_ hc hi
    · exact across.mpr rfl
    · simp [same,adj]
    · exact across.mpr rfl
    cases b <;> simp [same,adj]
  have ho' : f.g (insert (pt i (o b)) A) = f.g A := by rw [Set.insert_eq_of_mem ho]
  refine Box.replace hx ho' ?_
  refine h.project (i:=pt i (x b)) (j:=pt i (o b)) (k:=pt i (z b)) ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp [same,adj]

lemma spans (i : G.D) :
    f.g (insert (old i) (miss G (pt i u))) = 3 := by
  let A := insert (old i) (miss G (pt i u))
  have hc : pt i c ∈ A := .inr (by simp [same,adj])
  have ho (b : Bool) : pt i (o b) ∈ A := .inr (by cases b <;> simp [same,adj])
  have hy (b : Bool) : f.g (insert (pt i (y b)) A) = f.g A :=
    pushY h i b (.inl rfl) hc (ho b)
  have hm := f.mono (show ({pt i (y true), pt i (y false),pt i c} : Set _) ⊆
      insert (pt i (y true)) (insert (pt i (y false)) A) by grind)
  rw [Box.joined (hy true) (hy false),h.tri (by simp [same,adj])
    (by simp [same,adj]) (by simp [same,adj])] at hm
  exact le_antisymm (f.cap _) hm

lemma lower (i : G.D) :
    f.g (insert (old i) (old '' G.miss i)) = f.g (old '' G.miss i) + 1 := by
  have hu : old '' G.miss i ⊆ miss G (pt i u) := by
    rintro _ ⟨j,hj,rfl⟩
    exact across.mpr hj
  apply f.lower _ hu
  exact le_antisymm (f.add ..) (by linarith [spans h i,h.plane (pt i u)])

omit h in
theorem down (G : Graph) (p : (graph G).atMost 3) : G.atMost 3 := by
  refine (contract (G:=single G.miss) (P:=single (miss G)) (r:=3) (ι:=old)
    (fun _ _ e => Sum.inl.inj e) (T:=∅) (by simp) (k:=3) (by norm_num)
    (e:=1) zero_lt_one le_rfl ?_ p.possible).broadcast
  intro f hf
  constructor
  · simp only [f.zero,zero_add,one_mul]
    exact f.cap _
  rintro i J _ (rfl : J = G.miss i)
  simp only [Set.empty_union]
  exact (lower (Bound3.of_graph (G:=graph G) hf) i).ge

end Mirror

end
end RateCut
