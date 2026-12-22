import Threshold.RatePorts

/-! Replacing every old vertex by a cycle of links gives maximum missing degree four. -/

namespace RateCut
open Finset Function
open scoped Classical
noncomputable section

namespace Ports
variable {G : Graph}
inductive Label
  | main | leaf | pin (b : Bool)
  deriving Fintype, DecidableEq

open Label

abbrev At (G : Graph) := Node G × Label
def m (k : Node G) : At G := (k,main)
def l (k : Node G) : At G := (k,leaf)
def p (k : Node G) (b : Bool) : At G := (k,pin b)
def line (k : Node G) : Set (At G) := {m k,m (succ k),l k}
def pair (k : Node G) : Set (At G) := {p k true,p k false}

variable (s : Sym G)
def miss : At G → Set (At G)
  | (k,main) => pair k ∪ pair (pred k)
  | (k,leaf) => pair k ∪ l '' ext s k
  | (k,pin b) => insert (p k (!b)) (line k)

lemma off (t : At G) : t ∉ miss s t := by
  rcases t with ⟨k,_|_|b⟩ <;> simp [miss,pair,line,m,l,p,ext_ne]

def graph : Graph where
  D := At G
  miss := miss s
  loop := off s

lemma hits (k : Node G) {z} (hz : z ∈ line k) : pair k ⊆ miss s z := by
  rcases hz with rfl | rfl | hz
  · exact Set.subset_union_left
  · simp [m,miss]
  rw [Set.mem_singleton_iff.mp hz]
  exact Set.subset_union_left

lemma opposite (k : Node G) {z} (hz : z ∈ pair k) : line k ⊆ miss s z := by
  rcases hz with rfl | hz
  · exact Set.subset_insert ..
  rw [Set.mem_singleton_iff.mp hz]
  exact Set.subset_insert ..

theorem symm : Sym (graph s) := by
  rintro a ⟨k,_|_|b⟩ h
  · rcases h with h|h
    · exact opposite s k h (.inl rfl)
    exact opposite s (pred k) h (by simp [line,m,l])
  · rcases h with h|⟨j,hj,rfl⟩
    · exact opposite s k h (by simp [line,m,l])
    exact .inr ⟨k,ext_rev s hj,rfl⟩
  rcases h with rfl | h
  · change p k b ∈ insert (p k (!(!b))) (line k)
    rw [Bool.not_not]; exact .inl rfl
  exact hits s k h (by cases b <;> simp [pair,p])

theorem four : ∀ z, ((graph s).miss z).ncard ≤ 4 := by
  have hp (k : Node G) : (pair k).ncard ≤ 2 :=
    (Set.ncard_insert_le _ _).trans (by simp)
  rintro ⟨k,_|_|b⟩
  · exact (Set.ncard_union_le ..).trans (Nat.add_le_add (hp _) (hp _))
  · exact (Set.ncard_union_le ..).trans ((Nat.add_le_add (hp _)
      ((Set.ncard_image_le (Set.toFinite _)).trans (ext_small s k))).trans (by decide))
  change (insert (p k (!b)) (line k)).ncard ≤ 4
  exact (Set.ncard_insert_le _ _).trans (Nat.add_le_add_right
    ((Set.ncard_insert_le _ _).trans (Nat.add_le_add_right
      ((Set.ncard_insert_le _ _).trans (by rw [Set.ncard_singleton])) _)) _)

end Ports

end
end RateCut
