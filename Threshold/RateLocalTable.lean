import Threshold.RateFactor

/-! Local block tables implementing every missing edge in both orders. -/

namespace RateCut
open Finset Function
open scoped Classical
noncomputable section

namespace Frames3
open Matrix Polynomial Filter

variable {K I J L N : Type} [Field K]

variable [Fintype I] [DecidableEq I]

open Mirror Mirror.Label

abbrev Triple (I K : Type) := Matrix I I K × Matrix I I K × Matrix I I K

def dot (r c : Triple I K) := r.1 * c.1 + r.2.1 * c.2.1 + r.2.2 * c.2.2

def Bcol (I K : Type) [Fintype I] [DecidableEq I] [Field K] : Triple I K := (1,0,1)
def Brow (D : Matrix I I K) : Triple I K := (1,0,D)

variable (D : Matrix I I K) (R : Bool → Matrix I I K)

def columns : Label → Triple I K
  | u => (0,0,1)
  | v => (D,0,-1)
  | c => (0,1,0)
  | x _ => (1,1,1)
  | o j => (R j - 1,-1,0)
  | y j => (R j,0,1)
  | z j => (D,D,-R j)

def rows : Label → Triple I K
  | u => (0,0,1)
  | v => (1,0,-1)
  | c => (0,1,0)
  | x j => (1,R j - 1,D)
  | o j => (R j - 1,1 - R j,0)
  | y j => (R j,0,D)
  | z j => (1,R j - 1,-R j)

lemma old_clear (l : Label) (hl : l = c ∨ l = v) :
    dot (rows D R l) (Bcol I K) = 0 ∧ dot (Brow D) (columns D R l) = 0 := by
  rcases hl with rfl|rfl <;> simp [rows,columns,Brow,Bcol,dot]

lemma edges (cross : ∀ b, R b * R (!b) = -D) {l m : Label} (h : m ∈ adj l) :
    dot (rows D R l) (columns D R m) = 0 := by
  have hc (b : Bool) : R b * D = D * R b := by
    have h' : R (!b) * R b = -D := by simpa using cross (!b)
    have he := Matrix.mul_assoc (R b) (R (!b)) (R b)
    rw [cross,h',neg_mul,mul_neg,neg_inj] at he
    exact he.symm
  cases l <;> simp only [adj,Set.mem_insert_iff,Set.mem_singleton_iff] at h <;>
    (repeat' cases_type Or) <;> subst_vars <;>
    simp [rows,columns,dot,cross,sub_mul,hc]

lemma diagonal (hp : IsUnit (1+D).det) (hR : ∀ b, Allowed D (R b)) (l : Label) :
    IsUnit (dot (rows D R l) (columns D R l)).det := by
  cases l with
  | u | c => simp [dot,rows,columns]
  | v => simpa [dot,rows,columns,add_comm] using hp
  | x b =>
    have he : dot (rows D R (x b)) (columns D R (x b)) = R b + D := by
      simp [dot,rows,columns]
    rw [he]; exact (hR b).sum
  | o b =>
    have he : dot (rows D R (o b)) (columns D R (o b)) = R b * (R b-1) := by
      simp only [dot,rows,columns]
      noncomm_ring
    rw [he,Matrix.det_mul]
    exact (hR b).unit.mul (hR b).diff
  | y b =>
    simpa [dot,rows,columns] using (hR b).quad
  | z b =>
    have he : dot (rows D R (z b)) (columns D R (z b)) = R b * (R b+D) := by
      simp only [dot,rows,columns]
      noncomm_ring
    rw [he,Matrix.det_mul]
    exact (hR b).unit.mul (hR b).sum

end Frames3

end
end RateCut
