import Threshold.RankChain

/-! Lower certificates that do not use the existence of a code.
    A shift adds one to every feasible total. A reciprocal closure
    preserves all directed lower bounds. -/
namespace RateCut
open Fraction
open scoped Classical
noncomputable section

namespace Graph
variable {G : Graph} {r q : ℝ} {n : ℕ}

theorem PMlow.plus (lo : G.PMlow q) : G.plus.PMlow (q+1) := by
  intro r b hb
  change Box (Option G.D) r at b
  change b.Meets (single G.extra) at hb
  let c := pull b (some : G.D → Option G.D)
  have ht := b.lower (hb none _ (G.plus.loop none) rfl)
    (show some '' (Set.univ : Set G.D) ⊆ G.extra none by
      rintro _ ⟨i,_,rfl⟩
      exact Option.some_ne_none _)
  have z : c.g Set.univ ≤ r-1 := by
    change b.g _ ≤ _
    linarith [b.cap (insert none (some '' Set.univ))]
  let d : Box G.D (r-1) := ⟨c.g,c.zero,c.mono,c.sub,c.add,z⟩
  have hd : d.Meets G.board.game := by
    rintro i J _ (rfl : J = G.miss i)
    change b.g (some '' insert i (G.miss i)) = b.g (some '' G.miss i)+1
    rw [Set.image_insert_eq]
    exact b.lower (hb (some i) _ (G.plus.loop _) rfl) (Set.subset_insert ..)
  exact le_sub_iff_add_le.mp (lo _ d hd)

theorem PMlow.shift (lo : G.PMlow q) (j : ℕ) : (G.shift j).PMlow (q+j) := by
  induction j with
  | zero => rw [Nat.cast_zero,add_zero]; exact @lo
  | succ j ih =>
    rw [show G.shift (j+1) = (G.shift j).plus from Function.iterate_succ_apply' ..,
      Nat.cast_succ,← add_assoc]
    exact ih.plus

theorem PMlow.reciprocal (lo : G.PMlow q) : G.reciprocal.PMlow q := by
  intro r b hb
  apply lo _ b
  rintro i J _ (rfl : J = G.miss i)
  exact b.lower (hb i _ (G.reciprocal.loop i) rfl) fun _ hi => .inl hi

theorem HasOrder.reciprocal (p : G.HasOrder n) : G.reciprocal.HasOrder n := by
  obtain ⟨S,h,hs⟩ := p
  have ht := h.image (H:=G.reciprocal) id (fun i => by
    rintro _ ⟨j,hj,rfl⟩
    exact Or.inl hj)
  exact ⟨_,ht,(Set.ncard_image_of_injective S (show Function.Injective (id : G.D → G.reciprocal.D) from fun _ _ e => e)).trans hs⟩

theorem Covered.ordered (p : G.Covered n) : G.FullOrder n := by
  intro i
  obtain ⟨S,hi,hs,m⟩ := p i
  refine ⟨S,?_,hs,hi⟩
  clear hs hi
  induction S,Set.toFinite S using Set.Finite.induction_on with
  | empty => exact .empty
  | @insert x T hx _ ih =>
    refine .add _ (fun y hy => m x (.inl rfl) y (.inr hy) (by grind)) ?_
    exact ih fun a ha b hb => m a (.inr ha) b (.inr hb)

theorem FullOrder.some (p : G.FullOrder n) (h : Nonempty G.D) : G.HasOrder n := by
  obtain ⟨i⟩ := h
  obtain ⟨S,hs,hn,_⟩ := p i
  exact ⟨S,hs,hn⟩

end Graph

namespace Fraction.Site
variable {a n : ℕ} {P : Cap a (n+1) 1} {G : Graph}

theorem lowerPM (hn : 0 < n) (h : Nonempty G.D) :
    (fraction G n P).PMlow (rate a (n+1)) := by
  intro r f hf
  by_contra! he
  have hs := slack_pos (by omega : 0 < n+1) he.le
  obtain ⟨i⟩ := h
  have ht := (tight ((scheme G n).certificate P f hs hf) hs hn rfl i).1
  unfold rate at he
  unfold slack at ht
  have h' := mul_lt_mul_of_pos_left he (by positivity : 0 < ((n+1:ℕ):ℝ))
  rw [mul_add,mul_div_cancel₀ _ (by positivity : ((n+1:ℕ):ℝ) ≠ 0)] at h'
  linarith

theorem two (G : Graph) (n : ℕ) (P : Cap a (n+1) 1) : (fraction G n P).HasOrder 2 := by
  let x : (fraction G n P).D := (scheme G n).basic P.toTest (top (Fin.last 2))
  let y : (fraction G n P).D := (scheme G n).basic P.toTest tip
  have hit : x ∈ (fraction G n P).miss y :=
    Set.mem_image_of_mem _ (show top (Fin.last 2) ∈ miss G n tip from rfl)
  have hx : y ≠ x := fun e => (fraction G n P).loop y (e.symm ▸ hit)
  have h : (fraction G n P).Ordered {x} := by
    rw [show ({x} : Set (fraction G n P).D) = insert x ∅ by ext; simp]
    exact (Graph.Ordered.add (G:=fraction G n P) x (Set.empty_subset _) .empty)
  exact ⟨_,.add y (Set.singleton_subset_iff.mpr hit) h,by
    rw [Set.ncard_insert_of_notMem (by simpa),Set.ncard_singleton]⟩

end Fraction.Site
end
end RateCut
