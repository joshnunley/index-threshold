import Threshold.RatePartialChart

/-! Splitting a symmetric graph preserves all field witnesses at or above three widths. -/

namespace RateCut
open Finset Function
open scoped Classical
noncomputable section

namespace Frames3
open Matrix Polynomial Filter

variable {K I J L N : Type} [Field K]

variable [Fintype N] [Fintype I] [DecidableEq I]


namespace Pin
open Ports Ports.Label
variable {G : Graph} (A : G.D → Chart N I K)

def col : At G → Matrix N I K
  | (k,pin true) => (A k.1).p
  | (k,pin false) => (A k.1).q
  | (k,_) => (A k.1).b

def row : At G → Matrix I N K
  | (k,pin true) => (A k.1).l
  | (k,pin false) => (A k.1).m
  | (k,_) => (A k.1).d

lemma self (z : At G) : row A z * col A z = 1 := by
  rcases z with ⟨k,_|_|(_|_)⟩ <;>
    simp [row,col,Chart.lp,Chart.mq,Chart.db]

variable (s : Sym G)
variable (hide : ∀ i j, j ∈ G.miss i → (A i).d * (A j).b = 0)
include hide


lemma clear (z w : At G) (hw : w ∈ miss s z) : row A z * col A w = 0 := by
  rcases z with ⟨k,_|_|b⟩
  · simp only [miss,pair,Set.mem_union,Set.mem_insert_iff,Set.mem_singleton_iff] at hw
    rcases hw with (rfl|rfl)|(rfl|rfl) <;> simp [row,col,p,pred,Chart.dp,Chart.dq]
  · rcases hw with h|⟨j,⟨e,hk,hj⟩,rfl⟩
    · simp only [pair,Set.mem_insert_iff,Set.mem_singleton_iff] at h
      rcases h with rfl|rfl <;> simp [row,col,p,Chart.dp,Chart.dq]
    rw [hk,hj]
    exact hide _ _ e.2.property
  simp only [miss,line,Set.mem_insert_iff,Set.mem_singleton_iff] at hw
  rcases hw with rfl|rfl|rfl|rfl <;> cases b <;>
    simp [p,m,l,row,col,succ,Chart.lq,Chart.mp,Chart.lb,Chart.mb]

end Pin

open Ports
namespace Fitting
variable {G : Graph}

theorem split (s : Sym G) (E : Fitting G N I K) (hc : 3*Fintype.card I ≤ Fintype.card N) :
    Nonempty (Fitting (graph s) N I K) := by
  let D (i) := (E.row i*E.col i)⁻¹ * E.row i
  have hd (i) : D i * E.col i = 1 := by
    unfold D
    rw [Matrix.mul_assoc]
    exact Matrix.nonsing_inv_mul _ (E.self i)
  choose A hb hD using fun i => more _ _ (hd i) hc
  have hh (i j) (h : j ∈ G.miss i) : (A i).d * (A j).b = 0 := by
    rw [hD,hb]
    unfold D
    rw [Matrix.mul_assoc,E.zero i j h,Matrix.mul_zero]
  exact ⟨Pin.col A,Pin.row A,fun i : At G => by rw [Pin.self]; simp,Pin.clear A s hh⟩

end Fitting
end Frames3

end
end RateCut
