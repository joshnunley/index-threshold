import Threshold.RateTight

/-! After contracting the two anchors, every requested increment is at least 1/b. -/

namespace RateCut
open Finset Function
open scoped Classical
noncomputable section

namespace Fraction
variable {a b c d x y z n : ℕ} {V W : Type} {r : ℝ}

namespace Site
variable {G : Graph} {f : Box (Site G.D n) r}

lemma data (hf : Satisfies (scheme G n) a b 1 f) (hs : 0 ≤ slack a b r)
    (hn : 0 < n) (hb : b = n+1) (h : Nonempty G.D) :
    Payload (single G.miss) (a+2:ℝ) (1/(b:ℝ)) src (T G.D n) f := by
  have hp : (0:ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  obtain ⟨i₀⟩ := h
  have ht := (tight hf hs hn hb i₀).2.1
  have hw : (b:ℝ) * (1/b) = 1 := mul_one_div_cancel hp.ne'
  constructor
  · apply le_of_mul_le_mul_left _ hp
    rw [mul_add,← mul_assoc,hw]
    unfold slack at hs
    linarith [mul_le_mul_of_nonneg_left (f.cap (T G.D n ∪ Set.range src)) hp.le]
  intro i J hi hg
  obtain ⟨h1,h2⟩ := (tight hf hs hn hb i).2.2
  apply le_of_mul_le_mul_left _ hp
  rw [mul_add,hw]
  rcases J.eq_empty_or_nonempty with he|⟨j,hj⟩
  · rw [he,Set.image_empty,Set.union_empty,ht,h1]
    linarith
  let A := T G.D n
  let B := src (n:=n) '' J
  let x : Site G.D n := src i
  let y : Site G.D n := dst i
  have hb' : src j ∈ B := Set.mem_image_of_mem _ hj
  have hl := f.merge (insert (src j) A) B (U:=A ∪ B) (T:={src j}) (by grind) (by grind)
  have hh := f.merge (insert y (insert x A)) (insert x (A ∪ B))
    (U:=insert y B) (T:=insert x A) (by grind) (by grind)
  have hr : f.g (insert y B) = f.g B + 1 := by
    have he : miss G n y = B := by
      change J = G.miss i at hg
      simp [miss,y,dst,B,hg]
    rw [← he]
    exact hf.demand y
  rw [hr] at hh
  rw [unit hf] at hl
  change b*f.g (insert x A) = _ at h1
  change b*f.g (insert y (insert x A)) = _ at h2
  have hj' : b*f.g (insert (src j) A) = 2*(b:ℝ)-1 := (tight hf hs hn hb j).2.2.1
  change (b:ℝ)*f.g (A ∪ B)+1 ≤ b*f.g (insert x (A ∪ B))
  linarith only [hj',h1,h2,mul_le_mul_of_nonneg_left hl hp.le,mul_le_mul_of_nonneg_left hh hp.le]

end Site

lemma pull_data {G : Game V} {D : Type} {g : Box D r} {e k : ℝ}
    {u : W → D} {v : V → W} {T : Set W} (h : Payload G k e v T (pull g u)) :
    Payload G k e (u ∘ v) (u '' T) g := by
  constructor
  · have h0 := h.total
    change g.g (u '' (T ∪ Set.range v)) ≤ _ at h0
    rwa [Set.image_union,← Set.range_comp] at h0
  intro i J hi hg
  have h1 := h.inc i J hi hg
  change g.g (u '' insert (v i) (T ∪ v '' J)) ≥ g.g (u '' (T ∪ v '' J)) + e at h1
  rwa [Set.image_insert_eq,Set.image_union,Set.image_image] at h1

end Fraction

end
end RateCut
