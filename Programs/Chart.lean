import Programs.Squares
import Edge.Sofic

/-! The diagram of a table of products. Six squares are tested for each listed product. A label
    that is trivial in every action of the table forces the unrestricted rate above six. -/

namespace RateCut.Force
open Finset Source
open scoped Classical
noncomputable section

/-! The twelve ordered pairs of distinct nodes. -/

def slotA (s : Fin 12) : Fin 4 := ⟨s.val/3,by omega⟩
def slotB (s : Fin 12) : Fin 4 := ⟨if s.val%3 < s.val/3 then s.val%3 else s.val%3+1,by split <;> omega⟩
def slot (i j : Fin 4) : Fin 12 :=
  ⟨(3*i.val + if j.val < i.val then j.val else j.val-1)%12,Nat.mod_lt _ (by omega)⟩

lemma slot_sides : ∀ s, slotA s ≠ slotB s := by decide
lemma slot_ends : ∀ i j, i ≠ j → slotA (slot i j) = i ∧ slotB (slot i j) = j := by decide

/-- The remaining joint of three. -/
def third (i k : Fin 3) : Fin 3 := ⟨(3-(i.val+k.val))%3,Nat.mod_lt _ (by omega)⟩

lemma third_eq : ∀ i k m : Fin 3, i ≠ k → i ≠ m → k ≠ m → third i k = m := by decide
lemma third_ne : ∀ i k : Fin 3, i ≠ k → i ≠ third i k ∧ k ≠ third i k := by decide

abbrev lift3 (i : Fin 3) : Fin 4 := i.castSucc

/-- The corners of a square. The second corner is the fourth joint. -/
def corner (i k : Fin 3) (n : Fin 4) : Fin 4 :=
  if n = 0 then lift3 i else if n = 1 then 3 else if n = 2 then lift3 k else lift3 (third i k)

lemma corner_inj : ∀ i k : Fin 3, i ≠ k → ∀ m n, corner i k m = corner i k n → m = n := by decide

lemma lift3_ne (i : Fin 3) : lift3 i ≠ 3 := (Fin.castSucc_lt_last i).ne

abbrev Pair := {p : Fin 3 × Fin 3 // p.1 ≠ p.2}

def corners (p : Pair) : Node ≃ Node :=
  Equiv.ofBijective (corner p.1.1 p.1.2) (Finite.injective_iff_bijective.mp
    fun m n h => corner_inj _ _ p.2 m n h)

variable {L : Type}

/-- The listed products of a table. -/
abbrev Products (t : Table L) := {r : L × L × L // t.R r.1 r.2.1 r.2.2}

/-- The port of a label over the fourth joint, on the way down. The unit uses its other port. -/
def down (t : Table L) (y : L) (k : Fin 3) : L × Fin 12 :=
  if y = t.e then (t.e,slot (lift3 k) 3) else (y,slot 3 (lift3 k))

lemma joins_slot (i j : Fin 4) (h : i ≠ j) : Joins (slotA (slot i j)) (slotB (slot i j)) i j :=
  .inl (slot_ends i j h)

lemma joins_down (t : Table L) (y : L) (k : Fin 3) :
    Joins (slotA (down t y k).2) (slotB (down t y k).2) 3 (lift3 k) := by
  unfold down
  split
  · have h := slot_ends (lift3 k) 3 (lift3_ne k)
    exact .inr h
  exact joins_slot _ _ (lift3_ne k).symm

/-- The diagram. Its squares compare a listed product with the product by the unit. -/
def chart (t : Table L) (w : L) (hw : w ≠ t.e) : Diagram L (L × Fin 12) (Products t × Pair) where
  e := t.e
  a s := slotA s.2
  b s := slotB s.2
  lab s := s.1
  sides s := slot_sides s.2
  unitPort := (t.e,slot 0 2)
  marked := (w,slot 0 2)
  distinct h := hw (Prod.mk.inj h).1.symm
  unitEdge := ⟨(slot_ends 0 2 (by decide)).1,(slot_ends 0 2 (by decide)).2,rfl⟩
  markEdge := slot_ends 0 2 (by decide)
  node q := corners q.2
  x q := (q.1.1.1,slot (lift3 q.2.1.1) 3)
  y q := down t q.1.1.2.1 q.2.1.2
  u q := (q.1.1.2.2,slot (lift3 q.2.1.1) (lift3 (third q.2.1.1 q.2.1.2)))
  v q := (t.e,slot (lift3 (third q.2.1.1 q.2.1.2)) (lift3 q.2.1.2))
  xedge q := joins_slot _ _ (lift3_ne _)
  yedge q := joins_down t _ _
  uedge q := joins_slot _ _ fun e =>
    (third_ne _ _ q.2.2).1 (Fin.castSucc_injective _ e)
  vedge q := joins_slot _ _ fun e =>
    (third_ne _ _ q.2.2).2 (Fin.castSucc_injective _ e).symm

/-- The converse. A trivial label rules out rate six for every encoder. -/
theorem obstruction [Fintype L] (t : Table L) (w : L) (hw : w ≠ t.e) (tr : t.Trivial w) :
    ¬ (chart t w hw).board.atMost 6 := by
  intro h
  obtain ⟨X,U,T,fr,ed,sq,mk⟩ := skeleton h
  have edge (x : L) {i j : Fin 4} (hij : i ≠ j) : X.Edge U i j (T (x,slot i j)) := by
    have e := ed (x,slot i j)
    change X.Edge U (slotA (slot i j)) (slotB (slot i j)) _ at e
    rwa [(slot_ends i j hij).1,(slot_ends i j hij).2] at e
  have ports : X.Ports U t (fun x i => T (x,slot (lift3 i) 3)) (fun x k => T (down t x k))
      (fun x i j => T (x,slot (lift3 i) (lift3 j))) := by
    refine ⟨fr,?_,fun x i => edge x (lift3_ne i),?_,fun x i j hij => edge x (Space.up_inj hij),?_⟩
    · intro k
      simp [down]
    · intro x k
      unfold down
      split
      · exact (edge t.e (lift3_ne k)).symm
      exact edge x (lift3_ne k).symm
    intro x y z r i k m hik him hkm
    have s := sq (⟨(x,y,z),r⟩,⟨(i,k),hik⟩)
    have hm := third_eq i k m hik him hkm
    simp only [chart,hm] at s
    exact s
  exact absurd mk (not_le.mpr (Space.no_trivial ports tr))

/-- A labeling by group elements that respects the listed products realizes the diagram. -/
theorem chart_realizes {Γ : Type} [Group Γ] (t : Table L) (w : L) (hw : w ≠ t.e) (l : L → Γ)
    (unit : l t.e = 1) (mul : ∀ x y z, t.R x y z → l x * l y = l z) :
    (chart t w hw).Realizes l := by
  refine ⟨unit,?_⟩
  rintro ⟨⟨⟨x,y,z⟩,r⟩,⟨⟨i,k⟩,hik⟩⟩
  have hm := third_ne i k hik
  have val (x : L) {i j : Fin 4} (hij : i ≠ j) :
      (chart t w hw).value l i (x,slot i j) = l x := by
    unfold Diagram.value
    exact ite_eq_left (slot_ends i j hij).1
  have c0 : (chart t w hw).node (⟨(x,y,z),r⟩,⟨(i,k),hik⟩) 0 = lift3 i := rfl
  have c1 : (chart t w hw).node (⟨(x,y,z),r⟩,⟨(i,k),hik⟩) 1 = 3 := rfl
  have c3 : (chart t w hw).node (⟨(x,y,z),r⟩,⟨(i,k),hik⟩) 3 = lift3 (third i k) := rfl
  rw [c0,c1,c3]
  have hy : (chart t w hw).value l 3 (down t y k) = l y := by
    unfold down
    split
    · rename_i e
      have h := slot_ends (lift3 k) 3 (lift3_ne k)
      unfold Diagram.value
      refine (ite_eq_right (show ¬ slotA (slot (lift3 k) 3) = 3 by
        rw [h.1]; exact lift3_ne k)).trans ?_
      change (l t.e)⁻¹ = l y
      rw [e,unit,inv_one]
    exact val y (lift3_ne k).symm
  change (chart t w hw).value l _ (x,slot (lift3 i) 3) * (chart t w hw).value l 3 (down t y k) =
    (chart t w hw).value l _ (z,slot (lift3 i) (lift3 (third i k))) *
      (chart t w hw).value l _ (t.e,slot (lift3 (third i k)) (lift3 k))
  rw [hy,val x (lift3_ne i),val z (Space.up_inj hm.1),val t.e (Space.up_inj hm.2.symm),unit,mul_one]
  exact mul x y z r

end
end RateCut.Force
