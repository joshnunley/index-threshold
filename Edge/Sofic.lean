import Edge.Witness
import Edge.Close

/-! A finite-set version of the sofic hypothesis, and the corresponding
    finite group table needed for a diagram. -/
namespace RateCut.Source
open Equiv
open scoped Classical
noncomputable section

variable {Γ I : Type} [Group Γ] [Fintype I]

structure Model (S : Finset Γ) (f : Γ → Perm I) (δ : ℝ) : Prop where
  unit : f 1 = 1
  mult : ∀ x ∈ S, ∀ y ∈ S, Close (f x * f y) (f (x*y)) δ
  free : ∀ x ∈ S, x ≠ 1 → ((fixed (f x)).card:ℝ) ≤ δ

def Sofic (Γ : Type) [Group Γ] :=
  ∀ (S : Finset Γ) (η : ℝ), 0 < η →
    ∃ n : ℕ, 0 < n ∧ ∃ f : Γ → Perm (Fin n), Model S f (η*n)

namespace Diagram
variable {L P Q : Type} (D : Diagram L P Q) (l : L → Γ)

def value (i : Node) (s : P) := if D.a s = i then l (D.lab s) else (l (D.lab s))⁻¹

structure Realizes : Prop where
  unit : l D.e = 1
  square : ∀ q, D.value l (D.node q 0) (D.x q) * D.value l (D.node q 1) (D.y q) =
    D.value l (D.node q 0) (D.u q) * D.value l (D.node q 3) (D.v q)

variable [Fintype L]

def table (d : ℕ) :=
  Finset.univ.image l ∪ Finset.univ.image (fun k => (l k)⁻¹) ∪
    (Finset.range (d+1)).image (fun j => (l (D.lab D.marked))^j)

variable {D l} {d : ℕ} {δ : ℝ} {f : Γ → Perm I}
  (h : Model (D.table l d) f δ)

lemma entry (D : Diagram L P Q) (l : L → Γ) (d : ℕ) (k : L) :
    l k ∈ D.table l d ∧ (l k)⁻¹ ∈ D.table l d :=
  ⟨Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))),
   Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ k)))⟩

lemma value_in (i : Node) (s : P) : D.value l i s ∈ D.table l d := by
  unfold value
  split
  · exact (entry D l d _).1
  exact (entry D l d _).2

lemma power_in {j : ℕ} (hj : j ≤ d) : (l (D.lab D.marked))^j ∈ D.table l d :=
  Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega : j < d+1)))

include h
lemma gain_close (hδ : 0 ≤ δ) (i : Node) (s : P) :
    Close (D.gain (f ∘ l) i s) (f (D.value l i s)) δ := by
  unfold gain value
  split
  · exact Close.refl _ hδ
  apply Close.inv
  obtain ⟨x,y⟩ := entry D l d (D.lab s)
  simpa [h.unit] using h.mult _ x _ y

lemma path_close (hδ : 0 ≤ δ) (i j : Node) (s t : P) :
    Close (D.gain (f ∘ l) i s * D.gain (f ∘ l) j t)
      (f (D.value l i s * D.value l j t)) (3*δ) := by
  rw [show 3*δ=δ+δ+δ by ring]
  exact ((gain_close h hδ i s).mul (gain_close h hδ j t)).trans
    (h.mult _ (value_in i s) _ (value_in j t))

lemma square_close (a : D.Realizes l) (hδ : 0 ≤ δ) (q : Q) :
    Close (D.left (f ∘ l) q) (D.right (f ∘ l) q) (6*δ) := by
  have e := path_close h hδ (D.node q 0) (D.node q 1) (D.x q) (D.y q)
  rw [a.square] at e
  rw [show 6*δ=3*δ+3*δ by ring]
  exact e.trans (path_close h hδ _ _ _ _).symm

lemma power_close (j : ℕ) (hj : j ≤ d) :
    Close ((f (l (D.lab D.marked)))^j) (f ((l (D.lab D.marked))^j)) (j*δ) := by
  induction j with
  | zero => simpa [h.unit] using Close.refl (1 : Perm I) (le_refl (0:ℝ))
  | succ j ih =>
    have hj' : j ≤ d := by omega
    rw [pow_succ,pow_succ,Nat.cast_succ,add_mul,one_mul]
    exact ((ih hj').post _).trans (h.mult _ (power_in hj') _ (entry D l d _).1)

end Diagram
end
end RateCut.Source
