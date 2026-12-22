import Threshold.RankCore
import Threshold.RateUniversal

/-! Fractional extraction. Both the anchor dimension and the dimension
    after one more symbol are forced by the two boundary rows. -/
namespace RateCut
open Block Fraction
open scoped Classical
noncomputable section

variable {Ω : Type 1} {κ : Ω → Type} [∀ a, Field (κ a)] {u v : ℕ}

namespace Fraction.Site

theorem extract_fraction {a n : ℕ} {P : Cap a (n+1) 1} {G : Graph}
    (hn : 0 < n) (h : Nonempty G.D)
    (p : Family κ (fraction G n P).board.game (rate a (n+1))) :
    Family κ G.board.game (a+2:ℝ) := by
  let H := scheme G n
  let u : Site G.D n → H.Wire P.toTest := H.basic P.toTest
  have hs : 0 ≤ slack a (n+1) (rate a (n+1)) := slack_pos (by omega) le_rfl
  refine Block.extract (ι:=u ∘ src) (T:=u '' T G.D n)
    (e:=1/((n+1:ℕ):ℝ)) (by positivity) (by positivity) ?_ p
  intro b hb
  have hf := H.certificate P b hs hb
  refine ⟨pull_data (data hf hs hn rfl h),?_⟩
  intro i
  change G.D at i
  obtain ⟨h₁,h₂,_⟩ := (tight hf hs hn rfl i).2
  have he : (pull b u).g (insert (src i) (T G.D n)) =
      (pull b u).g (T G.D n) + 1/((n+1:ℕ):ℝ) := by
    have hd : 0 < ((n+1:ℕ):ℝ) := by positivity
    apply mul_left_cancel₀ hd.ne'
    rw [mul_add,mul_one_div_cancel hd.ne']
    change ((n+1:ℕ):ℝ)*(pull b u).g (T G.D n) = _ at h₁
    change ((n+1:ℕ):ℝ)*(pull b u).g (insert (src i) (T G.D n)) = _ at h₂
    linarith
  change b.g (u '' insert (src i) (T G.D n)) = _ at he
  rw [Set.image_insert_eq] at he
  exact he

end Fraction.Site

theorem Graph.extract_shift (G : Graph) (j : ℕ) {r : ℝ} (hr : 0 ≤ r)
    (p : Family κ (G.shift j).board.game (r+j)) : Family κ G.board.game r := by
  induction j with
  | zero => simpa [shift] using p
  | succ j ih =>
    rw [show G.shift (j+1) = (G.shift j).plus from Function.iterate_succ_apply' ..,
      Nat.cast_succ,← add_assoc] at p
    change Family κ (single (G.shift j).extra) _ at p
    rw [Graph.more_eq] at p
    exact ih ((G.shift j).board.extract_isolate (by positivity) p)

theorem Board.extract_integer (G : Board) (m b j : ℕ) (hb : 0 < b)
    (p : Family κ (G.integer m b j).board.game (3+j:ℝ)) :
    Family κ G.game ((m:ℝ)/b) := by
  rw [show (3+j:ℝ)=((j+2:ℕ):ℝ)+1 by push_cast; ring] at p
  have h := ((G.core m b).pad j).extract_unicast (j+2) p
  rw [show ((j+2:ℕ):ℝ)+1=(3+j:ℝ) by push_cast; ring] at h
  exact G.extract_core _ _ hb ((G.core m b).extract_pad _ (by norm_num) h)

theorem Board.extract_universal (G : Board) (m b : ℕ) (hb : 0 < b)
    (h : 2*(v+1) < u) (hc : u.Coprime (v+1))
    (p : Family κ (G.universal m b u v hc).board.game (Goal.value u v)) :
    Family κ G.game ((m:ℝ)/b) := by
  unfold universal at p
  by_cases hz : Goal.rem u v = 0
  · rw [dite_eq_left hz,Goal.integer h hz] at p
    exact G.extract_integer _ _ _ hb p
  rw [dite_eq_right hz,Goal.interior h] at p
  have hp := Graph.extract_shift _ _ (by unfold rate; positivity) p
  have hi := Goal.small u v
  have ht := Site.extract_fraction (a:=Goal.rem u v) (n:=v) (by omega)
    (G.integer_ne m b (Goal.rem u v-1)) (P:=penny (Nat.pos_of_ne_zero hz) hi (Goal.reduced hc)) hp
  rw [show (Goal.rem u v:ℝ)+2 = 3+((Goal.rem u v-1:ℕ):ℝ) by
    exact_mod_cast (show Goal.rem u v + 2 = 3+(Goal.rem u v-1) by omega)] at ht
  exact G.extract_integer _ _ _ hb ht

end
end RateCut
