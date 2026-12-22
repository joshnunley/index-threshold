import Edge.Square
import Edge.Filter

/-! Realize all six types of requests, then let the finite correction budget vanish. -/
namespace RateCut.Source.Diagram
open Mark Equiv
open scoped Classical
noncomputable section

variable {L P Q I K : Type} [Field K] {D : Diagram L P Q} {σ : L → Perm I}

variable [Fintype L] [Fintype P]

theorem readable [Fintype I] (e : σ D.e = 1) (z : Data L P I K) (hB : D.base σ K z = 0)
    (res : ∀ q, act K (D.left σ q) (D.tag σ K q z) = act K (D.right σ q) (D.tag σ K q z))
    (mark : act K (σ (D.lab D.marked)) (z (mask D.marked)) = z (mask D.marked) →
      z (mask D.marked) = 0) : Readable D.game z := by
  have hz := good hB
  rintro i J _ ⟨S,hw,hS,rfl⟩ h
  have hk : Quiet z S := by
    intro t ht
    have hn : t ≠ i := by rintro rfl; exact hS ht
    exact h t (by simp [hn,ht])
  cases hw with
  | row i t hi => exact row hz hi hk
  | check b t hi => exact check hz hi hk
  | spread i => exact spread hz i hk
  | port s => exact port hz e s hk
  | square q => exact square hz q hk (res q)
  | pair => exact pair hz e hk mark

/-- A finite permutation approximation with finitely many powers of
    the marked word required to act almost freely. -/
def Approximable (D : Diagram L P Q) :=
  ∀ (d : ℕ) (ζ : ℝ), 0 < ζ → ∃ n : ℕ, 0 < n ∧ ∃ σ : L → Perm (Fin n), σ D.e = 1 ∧
    (∀ j < d, ((fixed ((σ (D.lab D.marked))^(j+1))).card:ℝ) ≤ ζ*n) ∧
    ∀ q, ((err (D.left σ q) (D.right σ q)).card:ℝ) ≤ ζ*n

variable [Fintype Q]

theorem achieve (h : D.Approximable) (K : Type) [Field K] :
    Block.Rate D.game K 6 := by
  intro ε he
  obtain ⟨d,ζ,hζ,hc⟩ := control Q (show 0 < ε/2 from by positivity)
  obtain ⟨n,hn,σ,e,hm,hs⟩ := h d ζ hζ
  have cost := hc (σ (D.lab D.marked)) (D.left σ) (D.right σ)
    (by simpa using hm) (by simpa using hs) K
  have code := six (σ (D.lab D.marked)) (D.left σ) (D.right σ)
    (mask D.marked) (D.tag σ K) (D.base σ K) (readable e) (by simpa) cost
  have h' := code (ε/2) (by positivity)
  rw [show 6+ε/2+ε/2=6+ε by ring] at h'
  exact h'

theorem unicast (h : D.Approximable) : (D.board.unicast 5).AllLinear 6 := by
  intro K _
  exact Block.from_encoder (Board.linear_unicast (A:=D.board) (achieve h K) (by norm_num))

end
end RateCut.Source.Diagram
