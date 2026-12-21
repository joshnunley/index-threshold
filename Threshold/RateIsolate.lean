import Threshold.RateBoard

/-! Disjoint isolates translate an arbitrary nonnegative threshold. -/

namespace RateCut
open Finset Function
open scoped Classical
noncomputable section

namespace Board
variable (G : Board) {r : ℝ}

inductive More : Game (Option G.D)
  | alone : More none {x | x ≠ none}
  | old (i J) (hi : i ∉ J) (hg : G.game i J) : More (some i) (insert none (some '' J))

def isolate : Board where
  D := Option G.D
  game := G.More
  ok := by
    rintro (_|i)
    · exact ⟨{x | x ≠ none},fun h => h rfl,More.alone⟩
    obtain ⟨J,hi,hg⟩ := G.ok i
    exact ⟨_,by simp [hi],More.old i J hi hg⟩

lemma isolate_down (hr : 0 ≤ r) (p : G.isolate.atMost (r+1)) : G.atMost r := by
  refine (contract (G:=G.game) (P:=G.More) (r:=r+1) (ι:=some) (Option.some_injective _)
    (T:={none}) (by simp) hr (e:=1) zero_lt_one le_rfl ?_
    p.possible).broadcast
  intro b hb
  constructor
  · rw [hb.one (show Proper G.More from G.isolate.ok),one_mul,add_comm 1 r]
    exact b.cap _
  intro i J hi hg
  rw [Set.singleton_union]
  exact (hb _ _ (by simp [hi]) (More.old i J hi hg)).ge

lemma isolate_up (p : G.atMost r) : G.isolate.atMost (r+1) := by
  intro ε he
  obtain ⟨Q,B,fq,fb,F,hq,hf,hv⟩ := p ε he
  let _ : Nonempty Q := Fintype.card_pos_iff.mp (by omega)
  have hB : 0 < Fintype.card B := Fintype.card_pos_iff.mpr ⟨F (fun _ => Classical.arbitrary Q)⟩
  let H (x : Option G.D → Q) := (F (x ∘ some),x none)
  refine ⟨Q,B × Q,fq,inferInstance,H,hq,?_,?_⟩
  · change Valid G.More H
    intro i S hi hg x y hxy ha
    cases hg with
    | alone => exact congrArg Prod.snd hxy
    | old j J hj hjg =>
      apply validAt hf hj hjg (congrArg Prod.fst hxy)
      intro t ht
      exact look_eq.mp ha (some t) (by simpa using ht)
  rw [Fintype.card_prod,vol_prod _ hB (by omega),vol_self hq]
  linarith

theorem isolate_iff (hr : 0 ≤ r) : G.isolate.atMost (r+1) ↔ G.atMost r :=
  ⟨G.isolate_down hr,G.isolate_up⟩

def pad (n : ℕ) : Board := isolate^[n] G

theorem pad_iff (n : ℕ) (hr : 0 ≤ r) : (G.pad n).atMost (r+n) ↔ G.atMost r := by
  induction n with
  | zero => simp [pad]
  | succ n ih =>
    have hp : G.pad (n+1) = (G.pad n).isolate := Function.iterate_succ_apply' ..
    rw [hp,Nat.cast_succ,← add_assoc,(G.pad n).isolate_iff (by positivity)]
    exact ih

end Board

end
end RateCut
