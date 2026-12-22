import Threshold.RateFour
import Threshold.RateUniversal

/-! The incidence construction supplies a missing triangle through
    every vertex. Padding turns these into the frames used by the walks. -/
namespace RateCut
open Function
open scoped Classical
noncomputable section
namespace Graph
def Covered (G : Graph) (k : ℕ) : Prop :=
  ∀ i, ∃ S : Set G.D, i ∈ S ∧ S.ncard = k ∧
    ∀ x ∈ S, ∀ y ∈ S, y ≠ x → y ∈ G.miss x

variable {G : Graph} {k : ℕ}

lemma Covered.frames (h : G.Covered k) : Framed (single G.miss) k := by
  intro i
  obtain ⟨S,hi,hs,hc⟩ := h i
  refine ⟨S,hi,hs,?_⟩
  intro A B F hf x y he ha
  funext u
  by_cases hu : u ∈ S
  · apply validAt hf (G.loop u) rfl he
    intro v hv
    exact ha v (fun hvs => hv (.inr (hc u hu v hvs (fun e => hv (.inl e)))))
  exact ha u hu

lemma Covered.plus (h : G.Covered k) (hn : Nonempty G.D) : G.plus.Covered (k+1) := by
  change ∀ i : Option G.D, ∃ S : Set (Option G.D), i ∈ S ∧ S.ncard = k+1 ∧
    ∀ x ∈ S, ∀ y ∈ S, y ≠ x → y ∈ G.extra x
  intro i
  have he : ∃ j : G.D, i = none ∨ i = some j := by
    cases i with
    | none => exact ⟨Classical.choice hn,.inl rfl⟩
    | some j => exact ⟨j,.inr rfl⟩
  obtain ⟨j,hj⟩ := he
  obtain ⟨S,hi,hs,hc⟩ := h j
  refine ⟨insert none (some '' S),?_,?_,?_⟩
  · rcases hj with rfl|rfl
    · exact .inl rfl
    exact .inr (Set.mem_image_of_mem some hi)
  · rw [Set.ncard_insert_of_notMem (by simp),Set.ncard_image_of_injective _ (Option.some_injective _),hs]
  rintro _ (rfl|⟨x,hx,rfl⟩) y hy hne
  · exact hne
  rcases hy with rfl|⟨y,hy,rfl⟩
  · exact .inl rfl
  exact .inr (Set.mem_image_of_mem some (hc x hx y hy (fun e => hne (congrArg some e))))

lemma Covered.shift (h : G.Covered k) (hn : Nonempty G.D) (j : ℕ) :
    (G.shift j).Covered (k+j) := by
  induction j with
  | zero => exact h
  | succ j ih =>
    rw [show G.shift (j+1) = (G.shift j).plus from Function.iterate_succ_apply' ..]
    apply ih.plus
    cases j with
    | zero => exact hn
    | succ j =>
      rw [show G.shift (j+1) = (G.shift j).plus from Function.iterate_succ_apply' ..]
      exact ⟨none⟩

end Graph

namespace Ports
open Label
variable {G : Graph}

theorem covered (s : Sym G) : (graph s).Covered 3 := by
  intro i
  have hex : ∃ (k : Node G) (z : At G), z ∈ line k ∧
      i ∈ ({p k true,p k false,z} : Set (At G)) := by
    change At G at i
    rcases i with ⟨k,_|_|b⟩
    · exact ⟨k,m k,.inl rfl,.inr (.inr rfl)⟩
    · exact ⟨k,l k,.inr (.inr rfl),.inr (.inr rfl)⟩
    cases b
    · exact ⟨k,m k,.inl rfl,.inr (.inl rfl)⟩
    exact ⟨k,m k,.inl rfl,.inl rfl⟩
  obtain ⟨k,z,hz,hi⟩ := hex
  refine ⟨{p k true,p k false,z},hi,?_,?_⟩
  · have hu : p k true ≠ z := fun e => off s _ (e ▸ hits s k hz (.inl rfl))
    have hv : p k false ≠ z := fun e => off s _ (e ▸ hits s k hz (.inr rfl))
    change ({p k true,p k false,z} : Set (At G)).ncard = 3
    rw [Set.ncard_insert_of_notMem (by simp [hu,show p k true ≠ p k false by simp [p]]),Set.ncard_insert_of_notMem (by simp [hv])]
    simp
  change ∀ x ∈ ({p k true,p k false,z} : Set (At G)),
    ∀ y ∈ ({p k true,p k false,z} : Set (At G)), y ≠ x → y ∈ miss s x
  rintro _ (rfl|rfl|rfl) _ (rfl|rfl|rfl) hne
  · exact False.elim (hne rfl)
  · exact .inl rfl
  · exact .inr hz
  · exact .inl rfl
  · exact False.elim (hne rfl)
  · exact .inr hz
  · exact hits s k hz (.inl rfl)
  · exact hits s k hz (.inr rfl)
  exact False.elim (hne rfl)
end Ports

end
end RateCut
