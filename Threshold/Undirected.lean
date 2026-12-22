import Threshold.SizeFour
import Threshold.RateUniversal

/-! Symmetric completion costs no decoding information in the reverse direction.
    The forward step for a general broadcast is deliberately absent. -/
namespace RateCut
open Function
open scoped Classical
noncomputable section

namespace Graph
variable (G : Graph) {r : ℝ}

def reciprocal : Graph where
  D := G.D
  miss i := { j | j ∈ G.miss i ∨ i ∈ G.miss j }
  loop i := by simp [G.loop i]

theorem reciprocal_sym : Sym G.reciprocal := fun _ _ h => Or.symm h

theorem reciprocal_down (p : G.reciprocal.atMost r) : G.atMost r := by
  intro ε he
  obtain ⟨Q,B,fq,fb,F,hq,hf,hv⟩ := p ε he
  refine ⟨Q,B,fq,fb,F,hq,?_,hv⟩
  rintro i J _ (rfl : J = G.miss i) x y hx hy
  apply hf i _ (G.reciprocal.loop i) rfl x y hx
  apply look_eq.mpr
  intro j hj
  apply look_eq.mp hy
  rintro (h|h)
  · exact hj (.inl h)
  exact hj (.inr (.inl h))

lemma plus_sym (s : Sym G) : Sym G.plus := by
  change ∀ i j, i ∈ G.extra j → j ∈ G.extra i
  rintro (_|i) (_|j) <;> simp [extra]
  exact s _ _

lemma shift_sym (s : Sym G) (j : ℕ) : Sym (G.shift j) := by
  induction j with
  | zero => exact s
  | succ j ih =>
    rw [show G.shift (j+1) = (G.shift j).plus from Function.iterate_succ_apply' ..]
    exact plus_sym _ ih

lemma shift_ne (h : Nonempty G.D) (j : ℕ) : Nonempty (G.shift j).D := by
  cases j with
  | zero => exact h
  | succ j =>
    rw [show G.shift (j+1) = (G.shift j).plus from Function.iterate_succ_apply' ..]
    exact ⟨none⟩

end Graph

namespace Board
open Frames3
variable (G : Board) {r : ℝ}

def compress (j : ℕ) : Board := (fun H : Board => H.isolate.doubleAt 0)^[j] G

lemma compress_iff (j : ℕ) : (G.compress j).atMost 3 ↔ G.atMost 3 := by
  induction j with
  | zero => exact Iff.rfl
  | succ j ih =>
    rw [show G.compress (j+1) = (G.compress j).isolate.doubleAt 0 from
      Function.iterate_succ_apply' ..]
    have h := (G.compress j).isolate.doubleAt_iff 0
    have h' := (G.compress j).isolate_iff (by norm_num : (0:ℝ) ≤ 3)
    norm_num at h h'
    exact h.trans (h'.trans ih)

def directedThree (m b j : ℕ) := ((G.core m b).compress j).unicast 2

lemma directedThree_iff (m b j : ℕ) (hb : 0 < b) :
    (G.directedThree m b j).atMost 3 ↔ G.atMost ((m:ℝ)/b) := by
  have h := ((G.core m b).compress j).unicast_iff 2
  norm_num at h
  exact h.trans (((G.core m b).compress_iff j).trans (G.core_iff m b hb))

lemma directedThree_ne (m b j : ℕ) : Nonempty (G.directedThree m b j).D := by
  have hn : Nonempty ((G.core m b).compress j).D := by
    cases j with
    | zero => exact G.core_ne m b
    | succ j =>
      rw [show (G.core m b).compress (j+1) = ((G.core m b).compress j).isolate.doubleAt 0 from
        Function.iterate_succ_apply' ..]
      exact ⟨none⟩
  obtain ⟨i⟩ := hn
  exact ⟨(i,Sum.inl ∅)⟩

def symmetricThree (m b j : ℕ) := four (G.directedThree m b j)

theorem symmetricThree_ne (m b j : ℕ) : Nonempty (G.symmetricThree m b j).D := by
  obtain ⟨i⟩ := G.directedThree_ne m b j
  exact ⟨Ports.old (G:=Mirror.graph (G.directedThree m b j)) (Mirror.old i)⟩

theorem symmetricThree_spec (m b j : ℕ) (hb : 0 < b) :
    Sym (G.symmetricThree m b j) ∧
    (∀ i, ((G.symmetricThree m b j).miss i).ncard ≤ 4) ∧
    (∀ {K : Type} [Field K], LinearAt (G.directedThree m b j) K 3 →
      LinearAt (G.symmetricThree m b j) K 3) ∧
    (∀ r, (G.symmetricThree m b j).atMost r → 3 ≤ r) ∧
    ((G.symmetricThree m b j).atMost 3 → G.atMost ((m:ℝ)/b)) := by
  obtain ⟨s,d,u,l,h⟩ := degree_four (G.directedThree m b j)
  exact ⟨s,d,fun {_} _ => u,l (G.directedThree_ne m b j),
    fun p => (G.directedThree_iff m b j hb).mp (h p)⟩

end Board
end
end RateCut
