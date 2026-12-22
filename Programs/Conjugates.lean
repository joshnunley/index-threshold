import Programs.Semi

/-! The words that are trivial in a finitely presented group form a c.e. set. A witness is a
    product of conjugates of relators. -/

namespace RateCut.Force
open Primrec

abbrev Word (n : ℕ) := List (Fin n × Bool)

variable {n : ℕ}

/-- The value of a word in the presented group. -/
def value (rels : Set (FreeGroup (Fin n))) (w : Word n) : PresentedGroup rels :=
  PresentedGroup.mk rels (FreeGroup.mk w)

def cancel (x : Fin n × Bool) (l : Word n) : Word n :=
  match l with
  | [] => [x]
  | y :: l => if x.1 = y.1 ∧ x.2 = !y.2 then l else x :: y :: l

lemma reduce_fold (w : Word n) : FreeGroup.reduce w = w.foldr cancel [] := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    rw [FreeGroup.reduce.cons,ih,List.foldr_cons]
    cases w.foldr cancel [] <;> rfl

lemma reduce_primitive : Primrec (FreeGroup.reduce : Word n → Word n) := by
  have hc : Primrec₂ (cancel : Fin n × Bool → Word n → Word n) := by
    have x : Primrec fun q : ((Fin n × Bool) × Word n) × (Fin n × Bool) × Word n => q.1.1 :=
      fst.comp fst
    have y : Primrec fun q : ((Fin n × Bool) × Word n) × (Fin n × Bool) × Word n => q.2.1 :=
      fst.comp snd
    have l : Primrec fun q : ((Fin n × Bool) × Word n) × (Fin n × Bool) × Word n => q.2.2 :=
      snd.comp snd
    have step : Primrec₂ fun (p : (Fin n × Bool) × Word n) (q : (Fin n × Bool) × Word n) =>
        if p.1.1 = q.1.1 ∧ p.1.2 = !q.1.2 then q.2 else p.1 :: q.1 :: q.2 :=
      Primrec.ite ((Primrec.eq.comp (fst.comp x) (fst.comp y)).and
        (Primrec.eq.comp (snd.comp x) (Primrec.not.comp (snd.comp y)))) l
        (list_cons.comp x (list_cons.comp y l))
    have h := list_casesOn (f:=fun p : (Fin n × Bool) × Word n => p.2) (g:=fun p => [p.1])
      snd (list_cons.comp fst (const [])) step
    refine h.of_eq fun p => ?_
    rcases p with ⟨x,_|⟨y,l⟩⟩ <;> rfl
  have h : Primrec fun w : Word n => w.foldr cancel [] :=
    list_foldr (h:=fun (_ : Word n) (p : (Fin n × Bool) × Word n) => cancel p.1 p.2)
      Primrec.id (const []) (hc.comp (fst.comp snd) (snd.comp snd))
  exact h.of_eq fun w => (reduce_fold w).symm

lemma inverse_primitive : Primrec (FreeGroup.invRev : Word n → Word n) := by
  have h : Primrec fun w : Word n => (w.map fun x => (x.1,!x.2)).reverse :=
    list_reverse.comp (list_map Primrec.id
      ((fst.comp snd).pair (Primrec.not.comp (snd.comp snd))))
  exact h.of_eq fun w => rfl

/-- A conjugate of a relator or of its inverse. -/
def piece (rl : List (Word n)) (p : Word n × ℕ × Bool) : Word n :=
  p.1 ++ ((if p.2.2 = true then rl.getD p.2.1 [] else FreeGroup.invRev (rl.getD p.2.1 [])) ++
    FreeGroup.invRev p.1)

def product (rl : List (Word n)) (c : List (Word n × ℕ × Bool)) : Word n := c.flatMap (piece rl)

lemma product_primitive (rl : List (Word n)) : Primrec (product rl) := by
  have g : Primrec fun p : Word n × ℕ × Bool => rl.getD p.2.1 [] :=
    (list_getD []).comp (const rl) (fst.comp snd)
  have h : Primrec (piece rl) := list_append.comp fst (list_append.comp
    (Primrec.ite (Primrec.eq.comp (snd.comp snd) (const true)) g (inverse_primitive.comp g))
    (inverse_primitive.comp fst))
  exact list_flatMap Primrec.id (h.comp snd)

variable {rl : List (Word n)}

lemma mk_piece (u : Word n) (i : ℕ) (b : Bool) :
    FreeGroup.mk (piece rl (u,i,b)) = FreeGroup.mk u *
      (if b = true then FreeGroup.mk (rl.getD i []) else (FreeGroup.mk (rl.getD i []))⁻¹) *
      (FreeGroup.mk u)⁻¹ := by
  unfold piece
  rw [← FreeGroup.mul_mk,← FreeGroup.mul_mk,FreeGroup.inv_mk,mul_assoc]
  cases b
  · simp [FreeGroup.inv_mk]
  simp

lemma mk_product_append (c d : List (Word n × ℕ × Bool)) :
    FreeGroup.mk (product rl (c ++ d)) =
      FreeGroup.mk (product rl c) * FreeGroup.mk (product rl d) := by
  unfold product
  rw [List.flatMap_append,FreeGroup.mul_mk]

lemma mk_product_inv (c : List (Word n × ℕ × Bool)) :
    ∃ d, FreeGroup.mk (product rl d) = (FreeGroup.mk (product rl c))⁻¹ := by
  induction c with
  | nil => exact ⟨[],by simp [product]⟩
  | cons p c ih =>
    obtain ⟨d,hd⟩ := ih
    obtain ⟨u,i,b⟩ := p
    refine ⟨d ++ [(u,i,!b)],?_⟩
    have one (q : Word n × ℕ × Bool) : product rl [q] = piece rl q := by simp [product]
    have cons : product rl ((u,i,b) :: c) = product rl ([(u,i,b)] ++ c) := rfl
    rw [mk_product_append,hd,cons,mk_product_append,one,one,mk_piece,mk_piece,mul_inv_rev]
    congr 1
    cases b <;> simp

/-- The trivial words are the reduced products of conjugates of relators. -/
lemma trivial_iff (rels : Set (FreeGroup (Fin n))) (hr : ∀ x, x ∈ rels ↔ ∃ r ∈ rl, FreeGroup.mk r = x)
    (w : Word n) : value rels w = 1 ↔ ∃ c, FreeGroup.reduce w = FreeGroup.reduce (product rl c) := by
  constructor
  · intro h
    have h := PresentedGroup.mk_eq_one_iff.mp h
    suffices ∃ c, FreeGroup.mk w = FreeGroup.mk (product rl c) by
      obtain ⟨c,hc⟩ := this
      refine ⟨c,?_⟩
      rw [← FreeGroup.toWord_mk,hc,FreeGroup.toWord_mk]
    refine Subgroup.closure_induction (k:=Group.conjugatesOfSet rels)
      (p:=fun x _ => ∃ c, x = FreeGroup.mk (product rl c)) ?_ ?_ ?_ ?_ h
    · intro x hx
      obtain ⟨r,hm,hc⟩ := Group.mem_conjugatesOfSet_iff.mp hx
      obtain ⟨g,rfl⟩ := isConj_iff.mp hc
      obtain ⟨r,hr',rfl⟩ := (hr r).mp hm
      obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hr'
      refine ⟨[(g.toWord,i,true)],?_⟩
      have one : product rl [(g.toWord,i,true)] = piece rl (g.toWord,i,true) := by simp [product]
      rw [one,mk_piece,FreeGroup.mk_toWord]
      simp [hi]
    · exact ⟨[],by simp [product,FreeGroup.one_eq_mk]⟩
    · rintro x y _ _ ⟨c,rfl⟩ ⟨d,rfl⟩
      exact ⟨c ++ d,(mk_product_append c d).symm⟩
    rintro x _ ⟨c,rfl⟩
    obtain ⟨d,hd⟩ := mk_product_inv (rl:=rl) c
    exact ⟨d,hd.symm⟩
  rintro ⟨c,hc⟩
  unfold value
  rw [FreeGroup.reduce.exact hc]
  clear hc
  have hi (i : ℕ) : PresentedGroup.mk rels (FreeGroup.mk (rl.getD i [])) = 1 := by
    by_cases h : i < rl.length
    · apply PresentedGroup.one_of_mem
      rw [hr]
      exact ⟨_,List.getElem_mem h,by simp [h]⟩
    rw [List.getD_eq_default _ _ (by omega)]
    exact map_one (PresentedGroup.mk rels)
  induction c with
  | nil => exact map_one (PresentedGroup.mk rels)
  | cons p c ih =>
    obtain ⟨u,i,b⟩ := p
    have cons : product rl ((u,i,b) :: c) = product rl ([(u,i,b)] ++ c) := rfl
    have one : product rl [(u,i,b)] = piece rl (u,i,b) := by simp [product]
    rw [cons,mk_product_append,one,mk_piece,map_mul,ih,mul_one,map_mul,map_mul,map_inv]
    cases b
    · rw [ite_eq_right (by simp),map_inv,hi,inv_one,mul_one,mul_inv_cancel]
    rw [ite_eq_left rfl,hi,mul_one,mul_inv_cancel]

theorem word_problem_re {rels : Set (FreeGroup (Fin n))} (hf : rels.Finite) :
    REPred fun w : Word n => value rels w = 1 := by
  obtain ⟨s,rfl⟩ := hf.exists_finset_coe
  let rl : List (Word n) := s.toList.map FreeGroup.toWord
  have hr (x : FreeGroup (Fin n)) : x ∈ (↑s : Set _) ↔ ∃ r ∈ rl, FreeGroup.mk r = x := by
    simp only [rl,List.mem_map,Finset.mem_toList,Finset.mem_coe,exists_exists_and_eq_and,
      FreeGroup.mk_toWord,exists_eq_right]
  have h := Cert.Semi.witness (Q:=fun (w : Word n) (c : List (Word n × ℕ × Bool)) =>
    FreeGroup.reduce w = FreeGroup.reduce (product rl c))
    (Primrec.eq.comp (reduce_primitive.comp fst)
      (reduce_primitive.comp ((product_primitive rl).comp snd)))
  exact h.of_eq fun w => (trivial_iff _ hr w).symm

end RateCut.Force
