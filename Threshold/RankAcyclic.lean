import Threshold.RankPromises

/-! The two terminal constructions start with triples and preserve the
    appropriate acyclic witness and polymatroid obstruction. -/
namespace RateCut
open Fraction
open scoped Classical
noncomputable section

theorem Board.unicast_order (A : Board) : (A.unicast 2).FullOrder 3 := by
  let G := A.unicast 2
  have gen (i : A.D) (U : Set A.D) :
      let a : G.D := Clones.key (k:=2) i 0
      let c : G.D := Clones.key (k:=2) i 1
      let v : G.D := Clones.cl (k:=2) i U
      G.Ordered (insert c (insert a (insert v ∅))) ∧
      (insert c (insert a (insert v ∅)) : Set G.D).ncard = 3 := by
    intro a c v
    have ha : insert v ∅ ⊆ G.miss a := by
      rintro _ (rfl|h)
      · exact ⟨rfl,by simp [v,Clones.cl,Clones.key]⟩
      exact (Set.notMem_empty _ h).elim
    have hc : insert a (insert v ∅) ⊆ G.miss c := by
      rintro _ (rfl|rfl|h)
      · exact ⟨rfl,by simp [a,Clones.key]⟩
      · exact ⟨rfl,by simp [v,Clones.cl,Clones.key]⟩
      exact (Set.notMem_empty _ h).elim
    refine ⟨.add c hc (.add a ha (.add v (Set.empty_subset _) .empty)),?_⟩
    have ha' : a ∉ (insert v ∅ : Set G.D) := fun h => G.loop a (ha h)
    have hc' : c ∉ (insert a (insert v ∅) : Set G.D) := fun h => G.loop c (hc h)
    rw [Set.ncard_insert_of_notMem hc',Set.ncard_insert_of_notMem ha',
      Set.ncard_insert_of_notMem (Set.notMem_empty _),Set.ncard_empty]
  rintro ⟨i,(J|t)⟩
  · exact ⟨_,(gen i J).1,(gen i J).2,.inr (.inr (.inl rfl))⟩
  refine ⟨_,(gen i ∅).1,(gen i ∅).2,?_⟩
  fin_cases t
  · exact .inr (.inl rfl)
  · exact .inl rfl

namespace Graph
variable {G : Graph} {u v : ℕ}

/-- Directed counterpart of aboveTwo. Only the reciprocal closure is omitted. -/
def directAbove (G : Graph) (u v : ℕ) (hc : u.Coprime (v+1)) : Graph :=
  if h : Goal.rem u v = 0 then
    G.shift (Goal.part u v-3)
  else
    (Site.fraction (G.shift (Goal.rem u v-1)) v
      (penny (Nat.pos_of_ne_zero h) (Goal.small u v) (Goal.reduced hc))).shift
      (Goal.part u v-2)

lemma floor_at (h : 2*(v+1) < u) (hz : Goal.rem u v = 0) :
    3+(Goal.part u v-3) = Goal.part u v := by
  have he := Goal.parts u v
  have hn : 3 ≤ Goal.part u v := by
    by_contra! hy
    have := Nat.mul_le_mul_left (v+1) (show Goal.part u v ≤ 2 by omega)
    omega
  omega

theorem promises (hn : Nonempty G.D) (ho : G.HasOrder 3)
    (h : 2*(v+1) < u) (hc : u.Coprime (v+1)) :
    let q := Goal.value u v
    let l := Goal.part u v
    let H := G.directAbove u v hc
    let S := G.aboveTwo u v hc
    H.PMlow q ∧ H.HasOrder l ∧ S.PMlow q ∧ S.HasOrder l := by
  dsimp only [directAbove,aboveTwo]
  by_cases hz : Goal.rem u v = 0
  · rw [dite_eq_left hz,dite_eq_left hz,Goal.integer h hz]
    have hp := ho.shift (Goal.part u v-3)
    rw [floor_at h hz] at hp
    have hm : (G.shift (Goal.part u v-3)).PMlow (3+((Goal.part u v-3:ℕ):ℝ)) := by
      have ha : G.PMlow 3 := by norm_cast; exact ho.pm
      exact ha.shift _
    exact ⟨@hm,hp,@hm,hp⟩
  rw [dite_eq_right hz,dite_eq_right hz,Goal.interior h]
  have hi := Goal.small u v
  let A := G.shift (Goal.rem u v-1)
  let P := penny (Nat.pos_of_ne_zero hz) hi (Goal.reduced hc)
  have ht := Site.two A v P
  have hpm := @Site.lowerPM _ v P A (by omega) (G.shift_ne hn _)
  have eq : 2+(Goal.part u v-2) = Goal.part u v := by have := Goal.floor h; omega
  have ha := ht.shift (Goal.part u v-2)
  have hb := ht.reciprocal.shift (Goal.part u v-2)
  rw [eq] at ha hb
  exact ⟨hpm.shift _,ha,hpm.reciprocal.shift _,hb⟩

end Graph
end
end RateCut
