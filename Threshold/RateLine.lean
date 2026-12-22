import Threshold.RatePin

/-! At threshold three both tips and their neighborhoods can be replaced in every context. -/

namespace RateCut
open Finset Function
open scoped Classical
noncomputable section

namespace Box
variable {I : Type} {r : ℝ} {f : Box I r}
lemma same_span {A B : Set I} (hs : A ⊆ B) (he : f.g A = f.g B) (T) :
    f.g (A ∪ T) = f.g (B ∪ T) := by
  have h : f.g (A ∪ B) ≤ f.g A := by rw [Set.union_eq_self_of_subset_left hs,he]
  simpa only [Set.union_eq_self_of_subset_left hs] using (f.span (C:=T) h).symm

lemma all_span [Finite I] (A B : Set I) (h : ∀ z ∈ B, f.g (insert z A) = f.g A) :
    f.g (A ∪ B) = f.g A := by
  induction B,Set.toFinite B using Set.Finite.induction_on with
  | empty => simp
  | @insert z B _ _ ih =>
    rw [show A ∪ insert z B = insert z (A ∪ B) by grind,
      f.extend (h _ (.inl rfl)) Set.subset_union_left,ih (fun x hx => h x (.inr hx))]

end Box

namespace Ports
variable {G : Graph} {s : Sym G} {f : Box (At G) 3}

def Same (s : Sym G) (f : Box (At G) 3) (u v : At G) : Prop :=
  (∀ T, f.g (insert u T) = f.g (insert v T)) ∧
  (∀ T, f.g (miss s u ∪ T) = f.g (miss s v ∪ T))

lemma Same.trans {u v w} (h : Same s f u v) (d : Same s f v w) : Same s f u w :=
  ⟨fun t => (h.1 t).trans (d.1 t),fun t => (h.2 t).trans (d.2 t)⟩

variable (h : Bound3 f (miss s))
include h

lemma pin_rank (k : Node G) : f.g (pair k) = 2 :=
  h.pair (i:=p k true) (j:=p k false) (.inl rfl)

lemma line_bound (k : Node G) : f.g (line k) ≤ 1 := by
  have ht : f.g (insert (p k false) (line k)) ≤ 2 := h.plane (p k true)
  have hi : line k ⊆ miss s (p k false) := Set.subset_insert ..
  linarith [f.lower (h _) hi]

lemma same_link (k : Node G) {x y} (hx : x ∈ line k) (hy : y ∈ line k) :
    Same s f x y := by
  have ht (z) (hz : z ∈ line k) T : f.g (insert z T) = f.g (line k ∪ T) := by
    have hs := Set.singleton_subset_iff.mpr hz
    have he := le_antisymm (f.mono hs) ((line_bound h _).trans (h.one z).ge)
    simpa using Box.same_span hs he T
  have hn (z) (hz : z ∈ line k) T : f.g (pair k ∪ T) = f.g (miss s z ∪ T) := by
    have hs := hits s k hz
    exact Box.same_span hs (le_antisymm (f.mono hs)
      ((h.plane z).trans (pin_rank h k).ge)) T
  exact ⟨fun t => (ht x hx t).trans (ht y hy t).symm,
    fun t => (hn x hx t).symm.trans (hn y hy t)⟩

def old (i : G.D) := m (root (G:=G) i)

lemma propagate (k : Node G) : Same s f (old k.1) (l k) := by
  have h0 : ∀ j : Node G, Same s f (old j.1) (m j) := by
    apply path
    · exact fun _ => ⟨fun _ => rfl,fun _ => rfl⟩
    intro j hj
    exact hj.trans (same_link h j (.inl rfl) (.inr (.inl rfl)))
  exact (h0 k).trans (same_link h k (.inl rfl) (.inr (.inr rfl)))

end Ports

end
end RateCut
