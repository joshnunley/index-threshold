import Threshold.RateLine

/-! Recovering every old request from a degree-four limiting code. -/

namespace RateCut
open Finset Function
open scoped Classical
noncomputable section

namespace Ports

variable {G : Graph} {s : Sym G} {f : Box (At G) 3}
variable (h : Bound3 f (miss s))
include h

lemma crosses {i j : G.D} (hj : j ∈ G.miss i) :
    f.g (insert (old j) (miss s (old i))) = f.g (miss s (old i)) := by
  let e : Edge G := ⟨i,⟨j,hj⟩⟩
  let u := l (attach e)
  let v := l (attach (reverse s e))
  have hi : Same s f (old i) u := propagate h (attach e)
  have ht : Same s f (old j) v := propagate h (attach (reverse s e))
  have he : v ∈ miss s u := .inr ⟨attach (reverse s e),⟨e,rfl,rfl⟩,rfl⟩
  have ha := hi.2 {v}
  have hb := hi.2 ∅
  rw [Set.union_singleton,Set.union_singleton,Set.insert_eq_of_mem he] at ha
  simp only [Set.union_empty] at hb
  rw [ht.1,ha,hb]

lemma descent (i : G.D) :
    f.g (insert (old i) (old '' G.miss i)) = f.g (old '' G.miss i) + 1 := by
  let A := miss s (old i)
  let B := old '' G.miss i
  have ht : f.g (A ∪ B) = f.g A := by
    apply Box.all_span
    rintro _ ⟨j,hj,rfl⟩
    exact crosses h hj
  have he : f.g (insert (old i) (A ∪ B)) = f.g (A ∪ B) + 1 := by
    rw [ht]
    exact le_antisymm (by rw [← ht]; exact f.add ..)
      ((h _).ge.trans (f.mono (Set.insert_subset_insert Set.subset_union_left)))
  exact f.lower he Set.subset_union_right

omit h in
lemma inj : Injective (old (G:=G)) :=
  fun _ _ he => congrArg (fun z : At G => z.1.1) he

omit h in
theorem down (s : Sym G) (p : (graph s).atMost 3) : G.atMost 3 := by
  refine (contract (G:=single G.miss) (P:=single (miss s)) (r:=3) (ι:=old)
    inj (T:=∅) (by simp) (k:=3) (by norm_num)
    (e:=1) zero_lt_one le_rfl ?_ p.possible).broadcast
  intro f hf
  constructor
  · simp only [f.zero,zero_add,one_mul]
    exact f.cap _
  rintro i J _ (rfl : J = G.miss i)
  simp only [Set.empty_union]
  exact (descent (Bound3.of_graph (G:=graph s) hf) i).ge
end Ports

end
end RateCut
