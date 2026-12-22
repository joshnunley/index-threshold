import Programs.Chart
import Programs.Names

/-! The diagram of a table, from a finite list of products. The code of the diagram is a
    primitive recursive function of the list. -/

namespace RateCut.Force
open Finset Source Cert.DiagramCode
open scoped Classical
noncomputable section

/-- Numbers of labels, the marked label, and the listed products. The unit is label zero. -/
abbrev Code := (ℕ × ℕ) × List (ℕ × ℕ × ℕ)

/-- The number of a port. -/
def index (x s : ℕ) : ℕ := s + 12*x

def ends : List (ℕ × ℕ × ℕ) :=
  (List.finRange 12).map fun s => (s.val,(slotA s).val,(slotB s).val)

/-- The slots of a square: the first side, both choices for the second, and the other two. -/
def sides (p : Pair) : ℕ × (ℕ × ℕ) × ℕ × ℕ :=
  ((slot (lift3 p.1.1) 3).val,((slot (lift3 p.1.2) 3).val,(slot 3 (lift3 p.1.2)).val),
    (slot (lift3 p.1.1) (lift3 (third p.1.1 p.1.2))).val,
    (slot (lift3 (third p.1.1 p.1.2)) (lift3 p.1.2)).val)

def entry (t : ℕ × ℕ × ℕ) (s : ℕ × (ℕ × ℕ) × ℕ × ℕ) : Four :=
  (index t.1 s.1,(if t.2.1 = 0 then index 0 s.2.1.1 else index t.2.1 s.2.1.2),
    index t.2.2 s.2.2.1,index 0 s.2.2.2)

def allSides : List (ℕ × (ℕ × ℕ) × ℕ × ℕ) := (univ : Finset Pair).toList.map sides

def data (c : Code) : Data :=
  ((c.1.1,c.1.1*12),(0,index 0 (slot 0 2).val,index c.1.2 (slot 0 2).val),
    (List.range c.1.1).flatMap (fun x => ends.map fun s => (index x s.1,s.2.1,s.2.2,x)),
    c.2.flatMap fun t => allSides.map (entry t))

lemma index_primitive : Primrec₂ index :=
  Primrec.nat_add.comp .snd (Primrec.nat_mul.comp (.const 12) .fst)

theorem data_primitive : Primrec data := by
  open Primrec in
  have n : Primrec fun c : Code => c.1.1 := fst.comp fst
  have first : Primrec₂ fun (_ : Code) (x : ℕ) =>
      ends.map fun s => (index x s.1,s.2.1,s.2.2,x) :=
    list_map (const ends) (show Primrec₂ fun (p : Code × ℕ) (s : ℕ × ℕ × ℕ) =>
      (index p.2 s.1,s.2.1,s.2.2,p.2) from
        (index_primitive.comp (snd.comp fst) (fst.comp snd)).pair
          ((fst.comp (snd.comp snd)).pair ((snd.comp (snd.comp snd)).pair (snd.comp fst))))
  have he : Primrec₂ entry := by
    have t : Primrec fun p : (ℕ × ℕ × ℕ) × (ℕ × (ℕ × ℕ) × ℕ × ℕ) => p.1 := fst
    have s : Primrec fun p : (ℕ × ℕ × ℕ) × (ℕ × (ℕ × ℕ) × ℕ × ℕ) => p.2 := snd
    have y := fst.comp (snd.comp t)
    exact (index_primitive.comp (fst.comp t) (fst.comp s)).pair
      ((Primrec.ite (Primrec.eq.comp y (const 0))
        (index_primitive.comp (const 0) (fst.comp (fst.comp (snd.comp s))))
        (index_primitive.comp y (snd.comp (fst.comp (snd.comp s))))).pair
      ((index_primitive.comp (snd.comp (snd.comp t)) (fst.comp (snd.comp (snd.comp s)))).pair
        (index_primitive.comp (const 0) (snd.comp (snd.comp (snd.comp s))))))
  have second : Primrec₂ fun (_ : Code) (t : ℕ × ℕ × ℕ) => allSides.map (entry t) :=
    list_map (const allSides) (show Primrec₂ fun (p : Code × (ℕ × ℕ × ℕ))
      (s : ℕ × (ℕ × ℕ) × ℕ × ℕ) => entry p.2 s from he.comp (snd.comp fst) snd)
  exact (n.pair (nat_mul.comp n (const 12))).pair
    (((const 0).pair ((const _).pair (index_primitive.comp (snd.comp fst) (const _)))).pair
      ((list_flatMap (list_range.comp n) first).pair (list_flatMap snd second)))

/-- The code lists exactly the products of the table. -/
structure Lists (c : Code) (t : Table (Fin c.1.1)) : Prop where
  unit : t.e.val = 0
  sound : ∀ r ∈ c.2, ∃ x y z, t.R x y z ∧ (x.val,y.val,z.val) = r
  complete : ∀ x y z, t.R x y z → (x.val,y.val,z.val) ∈ c.2

theorem presents {c : Code} {t : Table (Fin c.1.1)} (h : Lists c t) (w : Fin c.1.1)
    (hm : w.val = c.1.2) (hw : w ≠ t.e) : Presents (data c) (chart t w hw) := by
  have num (x : Fin c.1.1) (s : Fin 12) :
      (finProdFinEquiv (x,s)).val = index x.val s.val := finProdFinEquiv_apply_val (x,s)
  have hd (y : Fin c.1.1) (k : Fin 3) : index (down t y k).1.val (down t y k).2.val =
      if y.val = 0 then index 0 (slot (lift3 k) 3).val else index y.val (slot 3 (lift3 k)).val := by
    unfold down
    by_cases e : y = t.e
    · rw [ite_eq_left e,ite_eq_left (by rw [e,h.unit]),h.unit]
    rw [ite_eq_right e,ite_eq_right fun e' => e (Fin.ext (e'.trans h.unit.symm))]
  have he (x y z : Fin c.1.1) (r : t.R x y z) (p : Pair) :
      square (chart t w hw) finProdFinEquiv (⟨(x,y,z),r⟩,p) = entry (x.val,y.val,z.val) (sides p) := by
    unfold square entry sides
    simp only [chart,num,hd,h.unit]
  refine ⟨Equiv.refl _,finProdFinEquiv,h.unit.symm,?_,?_,?_,?_⟩
  · change index 0 _ = (finProdFinEquiv (t.e,slot 0 2)).val
    rw [num,h.unit]
  · change index c.1.2 _ = (finProdFinEquiv (w,slot 0 2)).val
    rw [num,hm]
  · intro z
    simp only [data,ends,List.mem_flatMap,List.mem_range,List.mem_map,List.mem_finRange,true_and,
      exists_exists_eq_and]
    constructor
    · rintro ⟨x,hx,s,rfl⟩
      refine ⟨(⟨x,hx⟩,s),?_⟩
      unfold port
      rw [num]
      rfl
    rintro ⟨⟨x,s⟩,rfl⟩
    refine ⟨x.val,x.isLt,s,?_⟩
    unfold port
    rw [num]
    rfl
  intro z
  simp only [data,allSides,List.mem_flatMap,List.mem_map,mem_toList,mem_univ,true_and,
    exists_exists_eq_and]
  constructor
  · rintro ⟨r,hr,p,rfl⟩
    obtain ⟨x,y,z,hR,rfl⟩ := h.sound r hr
    exact ⟨(⟨(x,y,z),hR⟩,p),he x y z hR p⟩
  rintro ⟨⟨⟨⟨x,y,z⟩,r⟩,p⟩,rfl⟩
  exact ⟨_,h.complete x y z r,p,(he x y z r p).symm⟩

end
end RateCut.Force
