import Threshold.RatePinFit

/-! The same comparison with at most four missing neighbors and no additional length loss. -/

namespace RateCut
open Finset Function
open scoped Classical
noncomputable section

namespace Frames3
open Matrix Polynomial Filter

variable {K I J L N : Type} [Field K]

variable [Fintype N] [Fintype I] [DecidableEq I]


variable {G : Graph}

def four (G : Graph) := Ports.graph (Mirror.symmetric G : Sym (Mirror.graph G))

namespace Fitting

theorem toFour (E : Fitting G N I K) :
    ∃ (N' I' : Type) (_ : Fintype N') (_ : Fintype I') (_ : DecidableEq I')
      (m : ℕ), 0 < m ∧ Fintype.card I' = Fintype.card I * m ∧
      Fintype.card N' =
        (3*Fintype.card I + 3*(Fintype.card N - 3*Fintype.card I))*m ∧
      Nonempty (Fitting (four G) N' I' K) := by
  obtain ⟨M,J,fm,fj,dj,m,hm,hc,hl,⟨F⟩⟩ := E.convert
  refine ⟨M,J,fm,fj,dj,m,hm,hc,hl,F.split (Mirror.symmetric G) ?_⟩
  rw [hl,hc,← mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _)

end Fitting

theorem port_up (s : Sym G) (p : LinearAt G K 3) : LinearAt (Ports.graph s) K 3 := by
  intro ε he
  obtain ⟨N,I,fn,fi,di,hi,hr,⟨E⟩⟩ := p ε he
  let P := Fin (3*Fintype.card I-Fintype.card N)
  have hc : Fintype.card (N ⊕ P) = max (3*Fintype.card I) (Fintype.card N) := by
    simp only [Fintype.card_sum,P,Fintype.card_fin]
    omega
  refine ⟨N ⊕ P,I,inferInstance,fi,di,hi,?_,(E.pad P).split s (by rw [hc]; exact le_max_left ..)⟩
  rw [hc,Nat.cast_max,Nat.cast_mul]
  apply max_le _ hr
  push_cast
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right he.le) (Nat.cast_nonneg _)

theorem low (s : Sym G) (hn : Nonempty G.D) {r : ℝ} (h : (Ports.graph s).atMost r) :
    3 ≤ r := by
  obtain ⟨i⟩ := hn
  change Broadcast (single (Ports.miss s)) r at h
  obtain ⟨L⟩ := h.possible.limit
  let k := Ports.root i
  let a := Ports.p k true
  let b := Ports.p k false
  let c := Ports.m k
  have h0 (t : Ports.At G) : L.box.g (insert t (Ports.miss s t)) = L.box.g (Ports.miss s t)+1 := L.meets t _ ((Ports.graph s).loop t) rfl
  have ha : ({b,c} : Set (Ports.At G)) ⊆ Ports.miss s a :=
    Set.insert_subset_iff.mpr ⟨.inl rfl,Set.singleton_subset_iff.mpr (.inr (.inl rfl))⟩
  have hb : ({c} : Set (Ports.At G)) ⊆ Ports.miss s b :=
    Set.singleton_subset_iff.mpr (.inr (.inl rfl))
  have hy := L.box.lower (h0 a) ha
  have hz := L.box.lower (h0 b) hb
  have hw : L.box.g {c} = 1 := by
    simpa [L.box.zero] using L.box.lower (h0 c) (Set.empty_subset _)
  linarith [L.box.cap {a,b,c}]

theorem degree_four (G : Graph) : Sym (four G) ∧
    (∀ i, ((four G).miss i).ncard ≤ 4) ∧
    (∀ {K : Type} [Field K], LinearAt G K 3 → LinearAt (four G) K 3) ∧
    (Nonempty G.D → ∀ r : ℝ, (four G).atMost r → 3 ≤ r) ∧
    ((four G).atMost 3 → G.atMost 3) := by
  have s : Sym (Mirror.graph G) := Mirror.symmetric G
  exact ⟨Ports.symm s,Ports.four s,fun {_} _ p => port_up s (mirror_up p),
    fun ⟨i⟩ _ => low s ⟨Mirror.old i⟩,fun h => Mirror.down _ (Ports.down s h)⟩

end Frames3

end
end RateCut
