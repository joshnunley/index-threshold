import Threshold.RateIntegers

/-! Multiplying the rate by a positive integer through disjoint copies. -/

namespace RateCut
open Finset Function
open scoped Classical
noncomputable section

namespace Board
variable (G : Board) (n : ℕ)

def others (j : Fin n) (S : Set G.D) : Set (Fin n × G.D) :=
  {t | t.1 ≠ j ∨ t.2 ∈ S}

inductive Many : Game (Fin n × G.D)
  | mk (i J) (j : Fin n) (hi : i ∉ J) (hg : G.game i J) :
      Many (j,i) (G.others n j J)

def repeatGame : Board where
  D := Fin n × G.D
  game := G.Many n
  ok := by
    rintro ⟨j,i⟩
    obtain ⟨J,hi,hg⟩ := G.ok i
    exact ⟨_,by simp [others,hi],Many.mk i J j hi hg⟩

variable {G n} {r : ℝ}

lemma cut_store {Q : Type} {s : Finset (Fin n × G.D → Q)}
    (h : Store (G.Many n) s) (j : Fin n) :
    Store G.game (s.image (fun x i => x (j,i))) := by
  intro i J hi hg x hx y hy he
  obtain ⟨x,hx1,rfl⟩ := mem_image.mp hx
  obtain ⟨y,hy1,rfl⟩ := mem_image.mp hy
  refine h _ _ (by simp [others,hi]) (Many.mk i J j hi hg) _ hx1 _ hy1 ?_
  apply look_eq.mpr
  rintro ⟨k,t⟩ ht
  have hk : k = j := by by_contra hh; exact ht (.inr (.inl hh))
  subst k
  exact look_eq.mp he t (by simpa [others] using ht)

lemma cut_bound {Q : Type} {s : Finset (Fin n × G.D → Q)}
    (hn : 0 < n) :
    ∃ j : Fin n, #s ≤ #(s.image (fun x i => x (j,i))) ^ n := by
  let S := fun j : Fin n => s.image (fun x i => x (j,i))
  let f (x : ↥s) (j : Fin n) : ↥(S j) :=
    ⟨fun i => x.val (j,i),mem_image.mpr ⟨_,x.property,rfl⟩⟩
  have hin : Injective f := by
    intro a b h
    apply Subtype.ext
    funext ⟨j,i⟩
    exact congrFun (congrArg Subtype.val (congrFun h j)) i
  obtain ⟨j,_,hj⟩ := exists_max_image (univ : Finset (Fin n)) (fun i => #(S i))
    ⟨⟨0,hn⟩,mem_univ _⟩
  have hb := Fintype.card_le_of_injective f hin
  rw [Fintype.card_coe,Fintype.card_pi] at hb
  refine ⟨j,hb.trans ?_⟩
  calc
    _ ≤ ∏ _ : Fin n, #(S j) := by
      refine prod_le_prod (fun i hi => ?_)
      simpa only [Fintype.card_coe] using hj i hi
    _ = _ := by simp [S]

lemma repeat_down (hn : 0 < n) (p : (G.repeatGame n).atMost (n*r)) : G.atMost r := by
  apply Possible.broadcast
  intro ε he
  obtain ⟨Q,fq,s,hq,hs,hg,hv⟩ := p.possible ((n:ℝ)*ε) (by positivity)
  change (Fintype.card (Fin n × G.D):ℝ) - n*r ≤ vol _ #s + _ at hv
  rw [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul] at hv
  obtain ⟨j,hj⟩ := cut_bound (G:=G) (s:=s) hn
  refine ⟨Q,fq,_,hq,hs.image _,cut_store hg j,?_⟩
  have hw := vol_mono (q:=Fintype.card Q) (card_pos.mpr hs) hj
  rw [vol_pow] at hw
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < n by positivity)
  linarith!

lemma repeat_up (hn : 0 < n) (p : G.atMost r) : (G.repeatGame n).atMost (n*r) := by
  intro ε he
  obtain ⟨Q,B,fq,fb,F,hq,hf,hv⟩ := p (ε / n) (by positivity)
  let H (x : Fin n × G.D → Q) (j : Fin n) := F (fun i => x (j,i))
  refine ⟨Q,Fin n → B,fq,inferInstance,H,hq,?_,?_⟩
  · change Valid (G.Many n) H
    intro i S hi hg x y hxy ha
    cases hg with
    | mk i J j h g =>
      apply validAt hf h g (congrFun hxy j)
      intro t ht
      exact look_eq.mp ha (j,t) (by simpa [others] using ht)
  rw [Fintype.card_fun,Fintype.card_fin,vol_pow]
  have hp := mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg n)
  rwa [mul_add,mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)] at hp

theorem repeat_iff (hn : 0 < n) :
    (G.repeatGame n).atMost (n*r) ↔ G.atMost r :=
  ⟨repeat_down hn,repeat_up hn⟩

end Board

end
end RateCut
