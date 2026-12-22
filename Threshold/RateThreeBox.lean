import Threshold.RateMirror

/-! Span rules at three for the symmetry and degree transformations. -/

namespace RateCut
open Finset Function
open scoped Classical
noncomputable section

variable {I : Type} {f : Box I 3} {m : I → Set I} {i j k : I}

def Bound3 (f : Box I 3) (m : I → Set I) :=
  ∀ p, f.g (insert p (m p)) = f.g (m p)+1

lemma Bound3.of_graph {G : Graph} {f : Box G.D 3} (h : f.Meets (single G.miss)) :
    Bound3 f G.miss := fun p => h p _ (G.loop p) rfl

namespace Bound3

lemma one (h : Bound3 f m) (p : I) : f.g {p} = 1 := by
  simpa [f.zero] using f.lower (h p) (Set.empty_subset _)

lemma pair (h : Bound3 f m) (e : j ∈ m i) : f.g {i,j} = 2 := by
  rw [f.lower (h i) (Set.singleton_subset_iff.mpr e),h.one]; norm_num

lemma tri (h : Bound3 f m) (e : j ∈ m i) (d : k ∈ m i) (c : k ∈ m j) :
    f.g {i,j,k} = 3 := by
  have hs : ({j,k} : Set I) ⊆ m i := by simp [Set.insert_subset_iff,e,d]
  rw [f.lower (h i) hs, h.pair c]; norm_num

lemma plane (h : Bound3 f m) (i : I) : f.g (m i) ≤ 2 := by
  linarith [h i,f.cap (insert i (m i))]

lemma imply (h : Bound3 f m) {S : Set I} (hs : f.g S = 2) (he : S ⊆ m k)
    (hi : i ∈ m k) : f.g (insert i S) = f.g S := by
  refine le_antisymm ?_ (f.mono (Set.subset_insert ..))
  have hu := f.mono (Set.insert_subset_iff.mpr ⟨hi,he⟩)
  exact hu.trans ((h.plane _).trans hs.ge)

lemma project (h : Bound3 f m) {A : Set I} (e : j ∈ m i) (hi : i ∈ m k)
    (hj : j ∈ m k) {p : I} (hp : p ∈ m k) (ha : i ∈ A) (hb : j ∈ A) :
    f.g (insert p A) = f.g A :=
  f.extend (h.imply (h.pair e) (by simp [Set.insert_subset_iff,hi,hj]) hp)
    (by simp [Set.insert_subset_iff,ha,hb])

end Bound3

namespace Box

lemma joined {A : Set I} (h1 : f.g (insert i A) = f.g A)
    (h2 : f.g (insert j A) = f.g A) :
    f.g (insert i (insert j A)) = f.g A := by
  rw [f.extend h1 (Set.subset_insert ..),h2]

lemma replace {A : Set I} (h1 : f.g (insert i A) = f.g A)
    (h2 : f.g (insert j A) = f.g A)
    (h3 : f.g (insert k (insert i (insert j A))) = f.g (insert i (insert j A))) :
    f.g (insert k A) = f.g A := by
  have hx := joined h1 h2
  have hm := f.mono (show insert k A ⊆ insert k (insert i (insert j A)) by grind)
  rw [h3,hx] at hm
  exact le_antisymm hm (f.mono (Set.subset_insert ..))

end Box

end
end RateCut
