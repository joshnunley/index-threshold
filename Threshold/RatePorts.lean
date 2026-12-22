import Threshold.RateSendFit

/-! One port per incidence and one extra port per vertex. -/

namespace RateCut
open Finset Function
open scoped Classical
noncomputable section

def Sym (G : Graph) := ∀ i j, i ∈ G.miss j → j ∈ G.miss i

namespace Ports

variable {G : Graph}

abbrev Size (G : Graph) (i : G.D) := Fintype.card (G.miss i) + 1
abbrev Node (G : Graph) := Σ i : G.D, Fin (Size G i)
abbrev Edge (G : Graph) := Σ i : G.D, G.miss i
def root (i : G.D) : Node G := ⟨i,0⟩
def succ (k : Node G) : Node G := ⟨k.1,k.2+1⟩
def pred (k : Node G) : Node G := ⟨k.1,k.2-1⟩

@[simp] lemma next_back (k : Node G) : succ (pred k) = k := by
  unfold succ pred
  dsimp only
  rw [sub_add_cancel]
@[simp] lemma back_next (k : Node G) : pred (succ k) = k := by
  unfold succ pred
  dsimp only
  rw [add_sub_cancel_right]

def attach (e : Edge G) : Node G := ⟨e.1,((Fintype.equivFin (G.miss e.1)) e.2).castSucc⟩

lemma distinct : Injective (attach (G:=G)) := by
  rintro ⟨i,j⟩ ⟨k,l⟩ h
  obtain ⟨rfl,he⟩ := Sigma.mk.inj h
  exact congrArg (Sigma.mk i) ((Fintype.equivFin _).injective
    (Fin.castSucc_injective _ (eq_of_heq he)))

lemma path (P : Node G → Prop) (h : ∀ i, P (root i)) (hs : ∀ k, P k → P (succ k)) :
    ∀ k, P k := by
  rintro ⟨i,j⟩
  induction j using Fin.induction with
  | zero => exact h i
  | succ j ih =>
    have hx := hs ⟨i,j.castSucc⟩ ih
    simpa [succ,Fin.coeSucc_eq_succ] using hx

variable (s : Sym G)

def reverse (e : Edge G) : Edge G := ⟨e.2,⟨e.1,s _ _ e.2.property⟩⟩

@[simp] lemma twice (e : Edge G) : reverse s (reverse s e) = e := rfl

def ext (k : Node G) : Set (Node G) :=
  {l | ∃ e, k = attach e ∧ l = attach (reverse s e)}

lemma ext_rev {k l : Node G} (h : l ∈ ext s k) : k ∈ ext s l := by
  obtain ⟨e,rfl,rfl⟩ := h
  exact ⟨reverse s e,rfl,rfl⟩

lemma ext_ne (k : Node G) : k ∉ ext s k := by
  rintro ⟨e,rfl,h⟩
  have he : e.1 = e.2.val := congrArg Sigma.fst (distinct h)
  apply G.loop e.1
  exact (show ∀ a : G.D, a = e.2.val → a ∈ G.miss e.1 from by
    rintro _ rfl; exact e.2.property) _ he

lemma ext_small (k : Node G) : (ext s k).ncard ≤ 1 := by
  apply Set.ncard_le_one_iff_subsingleton.mpr
  rintro _ ⟨e,rfl,rfl⟩ _ ⟨d,h,rfl⟩
  rw [distinct h]

end Ports

end
end RateCut
