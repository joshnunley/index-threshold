import Threshold.RateRules

/-! Threshold-preserving replacement from AN §5.6 with one slot for each possible request. -/

namespace RateCut
open Finset Function
open scoped Classical
noncomputable section

namespace Clones
variable {I : Type} {G : Game I} {k : ℕ}

abbrev Pos (I : Type) (k : ℕ) := I × (Set I ⊕ Fin k)
def cl (i : I) (J : Set I) : Pos I k := (i,.inl J)
def key (i : I) (t : Fin k) : Pos I k := (i,.inr t)
def anchor (i : I) : Pos I k := cl i ∅

def bundle (S : Set I) : Set (Pos I k) := {p | ∃ i ∈ S, ∃ J : Set I, cl i J = p}
def row (i : I) : Set (Pos I k) := {p | p.1 = i}

def miss (G : Game I) (k : ℕ) : Pos I k → Set (Pos I k)
  | (i,.inl J) => if i ∉ J ∧ G i J then bundle J else ∅
  | (i,.inr t) => row i \ {key i t}

def game (G : Game I) (k : ℕ) := single (miss G k)

@[simp] lemma cl_bundle {i : I} {J S : Set I} :
    cl (k:=k) i J ∈ bundle S ↔ i ∈ S := by simp [cl,bundle]
@[simp] lemma key_bundle {i : I} {t : Fin k} {S : Set I} :
    key i t ∉ bundle S := by simp [key,cl,bundle]
lemma key_inj (i : I) : Injective (key (k:=k) i) := by
  intro a b e
  simpa [key] using e
lemma anchor_inj : Injective (anchor (k:=k) (I:=I)) :=
  fun _ _ he => congrArg Prod.fst he

lemma noLoop (G : Game I) (p : Pos I k) : p ∉ miss G k p := by
  rcases p with ⟨i,J|t⟩
  · change cl i J ∉ _
    rw [miss]
    split
    · simp [*]
    simp
  simp [miss,key]

lemma full (G : Game I) (k : ℕ) : Proper (game G k) :=
  fun i => ⟨_,noLoop G i,rfl⟩

lemma row_set (i : I) : bundle ({i} : Set I) ∪ Set.range (key (k:=k) i) = row i := by
  ext ⟨j,J|t⟩
  · change cl j J ∈ _ ↔ _
    simp [Set.mem_range,key,row,cl,bundle,eq_comm]
  change key j t ∈ _ ↔ _
  simp [Set.mem_range,key,row,cl,bundle,eq_comm]

lemma frame [Finite I] (G : Game I) (k : ℕ) : Framed (game G k) (k+1) := by
  rintro ⟨i,u⟩
  obtain ⟨J,hu⟩ : ∃ J : Set I, (i,u) ∈ insert (cl i J) (Set.range (key (k:=k) i)) := by
    rcases u with J|t
    · exact ⟨J,.inl rfl⟩
    exact ⟨∅,.inr ⟨t,rfl⟩⟩
  refine ⟨_,hu,?_,?_⟩
  · rw [Set.ncard_insert_of_notMem,Set.ncard_range_of_injective (key_inj i)]
    · simp
    simp [cl,key,Set.mem_range]
  intro A B F hf x y he h
  have hy (p : Pos I k) (hp : p.1 ≠ i) : x p = y p := by
    apply h
    rintro (rfl | ⟨a,rfl⟩) <;> exact hp rfl
  have hv (a : Fin k) : x (key i a) = y (key i a) := by
    refine validAt hf (noLoop G (key i a)) rfl he ?_
    intro p hp
    apply hy
    intro hpi
    apply hp
    by_cases hpk : p = key i a
    · exact .inl hpk
    exact .inr ⟨hpi,hpk⟩
  have hw : x (cl i J) = y (cl i J) := by
    refine validAt hf (noLoop G (cl i J)) rfl he ?_
    intro p hp
    by_cases hx : p ∈ insert (cl i J) (Set.range (key i))
    · rcases hx with h1|⟨a,rfl⟩
      · exact False.elim (hp (.inl h1))
      exact hv a
    exact h p hx
  ext p
  by_cases h1 : p ∈ insert (cl i J) (Set.range (key i))
  · rcases h1 with rfl|⟨a,rfl⟩
    · exact hw
    exact hv a
  exact h p h1

variable [Fintype I]

lemma ceiling (b : Box (Pos I k) (k+1:ℝ)) (hf : b.Meets (game G k)) (i : I) :
    b.g (bundle {i}) ≤ 1 := by
  have h := b.units_bound (S:=bundle {i}) (key i) (key_inj i) (fun a => key_bundle)
    (by
      intro a
      rw [row_set]
      exact hf _ _ (noLoop G (key i a)) rfl)
  rw [Fintype.card_fin] at h
  linarith

lemma payload (b : Box (Pos I k) (k+1:ℝ)) (hf : b.Meets (game G k)) :
    Payload G (k+1:ℝ) 1 anchor ∅ b := by
  refine ⟨by simp only [b.zero,zero_add,one_mul]; exact b.cap _,?_⟩
  intro i J hi hg
  simp only [Set.empty_union]
  have hp : anchor '' J ⊆ bundle (k:=k) J := by
    rintro _ ⟨j,hj,rfl⟩
    exact cl_bundle.mpr hj
  have hd : b.g (insert (cl i J) (bundle J)) = b.g (bundle J) + 1 := by
    have he : miss G k (cl i J) = bundle J := by
      simp [cl,miss,hi,hg]
    exact hf _ _ (by simpa only [he] using noLoop G (cl (k:=k) i J))
      (show game G k (cl i J) (bundle J) from he.symm)
  have hv : b.g (insert (cl i J) {anchor i}) = b.g {anchor i} := by
    apply le_antisymm _ (b.mono (Set.subset_insert ..))
    have he : insert (cl i J) {anchor i} ⊆ bundle (k:=k) {i} := by
      simp [Set.insert_subset_iff,anchor]
    rw [hf.one (full G k) _]
    exact (b.mono he).trans (ceiling b hf i)
  have hx := b.extend hv (Set.singleton_subset_iff.mpr
    (show anchor i ∈ insert (anchor i) (anchor '' J) from .inl rfl))
  have hy := b.mono (show insert (cl i J) (anchor '' J) ⊆
      insert (cl (k:=k) i J) (insert (anchor i) (anchor '' J)) by grind)
  rw [b.lower hd hp,hx] at hy
  exact hy

theorem down : Broadcast (game G k) (k+1:ℝ) → Broadcast G (k+1:ℝ) := by
  intro hp
  exact (contract (ι:=anchor (k:=k)) anchor_inj (T:=∅) (by simp) (by positivity)
    zero_lt_one le_rfl (fun b hf => payload b hf) hp.possible).broadcast

end Clones

end
end RateCut
