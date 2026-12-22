import Threshold.SymmetricRates

/-! One graph and two inputs. The positive witness is linear on D, the
    directed graph prepared at three. The converse is fully operational,
    including the change from the original source comparison to D. -/
namespace RateCut.Board
open Frames3
open scoped Classical
noncomputable section

variable (A : Board) {u v : ℕ}

theorem joint (m b j : ℕ) (hb : 0 < b) (h : 2*(v+1) < u) (hc : u.Coprime (v+1)) :
    let D := A.directedThree m b j
    let S := A.undirected m b j u v hc
    let q := Goal.value u v
    Sym S ∧
    (∀ {K : Type} [Field K] {δ : ℝ}, 0 ≤ δ → LinearAt D K (3+δ) → LinearAt S K (q+3*δ)) ∧
    (∀ {K : Type} [Field K], LinearAt D K 3 → LinearAt S K q) ∧
    (Fields.AnyAt D 3 → Fields.AnyAt S q) ∧
    (∀ r, S.atMost r → q ≤ r) ∧
    (S.atMost q → A.atMost ((m:ℝ)/b)) := by
  obtain ⟨s,lo,down⟩ := A.undirected_spec m b j hb h hc
  exact ⟨s,fun {_} _ {_} => A.undirected_up m b j h hc,
    fun {K} _ => by
      simpa using (A.undirected_up (K:=K) m b j h hc (δ:=0) le_rfl),
    A.undirected_any m b j h hc,lo,down⟩

theorem at_three (m b j : ℕ) :
    let D := A.directedThree m b j
    let S := A.undirected m b j 3 0 (by decide)
    S = Frames3.four D ∧ Sym S ∧ S.Covered 3 ∧
    (∀ i, (S.miss i).ncard ≤ 4) ∧
    Fintype.card S.D = 200 * Fintype.card D.D + 8 * arcs D := by
  let D := A.directedThree m b j
  have he : A.undirected m b j 3 0 (by decide) = Frames3.four D := by
    simp only [undirected,Graph.aboveTwo,Goal.rem,Goal.part,Nat.zero_add,
      Nat.reduceMod,↓reduceDIte,Nat.reduceDiv,Nat.reduceSub,Graph.shift,Function.iterate_zero_apply]
    rfl
  dsimp only
  rw [he]
  exact ⟨rfl,(degree_four D).1,Ports.covered (Mirror.symmetric _),(degree_four D).2.1,size_four D⟩

end
end RateCut.Board
