import Threshold.RatePathRank

/-! The two row bounds meet at equality and leave one old symbol per new block. -/

namespace RateCut
open Finset Function
open scoped Classical
noncomputable section

namespace Fraction
variable {a b c d x y z n : ℕ} {V W : Type} {r : ℝ}

namespace Site
variable {G : Graph} {f : Box (Site G.D n) r}

variable {I : Type}

def dst (i : I) : Site I n := row i false (Fin.last n)
def mate (i : I) : Site I n := row i true (Fin.last n)

lemma tight (hf : Satisfies (scheme G n) a b 1 f) (hs : 0 ≤ slack a b r)
    (hn : 0 < n) (hb : b = n+1) (i : G.D) :
    slack a b r = 0 ∧ b*f.g (T G.D n) = 2*(b:ℝ)-2 ∧
    b*f.g (insert (src i) (T G.D n)) = 2*(b:ℝ)-1 ∧
    b*f.g (insert (dst i) (insert (src i) (T G.D n))) = 2*(b:ℝ)-1 := by
  let A := T G.D n
  let x : Site G.D n := src i
  let y : Site G.D n := dst i
  let w : Site G.D n := mate i
  have h0 := line hf hn i false
  have h1 := line hf hn i true
  change b*f.g (A ∪ {x,y}) + _ ≤ _ at h0
  change b*f.g (A ∪ {row i true 0,w}) + _ ≤ _ at h1
  have ht := anchor hf hs
  change _ ≤ b*f.g A at ht
  have hw : f.g {w,x} = 2 := by
    have h : f.g (insert w (miss G n w)) = f.g (miss G n w) + 1 := hf.demand w
    rw [show miss G n w = {x} by simp [miss,w,mate,x],unit hf] at h
    rw [h]; norm_num
  have hu := f.merge (insert x A) (A ∪ {row i true 0,w}) (U:={w,x}) (T:=A) (by grind) (by grind)
  rw [hw] at hu
  have hm := f.mono (show insert x A ⊆ A ∪ {x,y} by grind)
  have h' : (b:ℝ) = n+1 := by exact_mod_cast hb
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h2 := mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg b)
  have h3 := mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg b)
  have hs' : (n:ℝ) * slack a b r = 0 := by
    linarith only [h0,h1,ht,h2,h3,h',mul_nonneg hn'.le hs]
  change slack a b r = 0 ∧ b*f.g A = 2*(b:ℝ)-2 ∧
    b*f.g (insert x A) = 2*(b:ℝ)-1 ∧ b*f.g (insert y (insert x A)) = 2*(b:ℝ)-1
  rw [show insert y (insert x A) = A ∪ {x,y} by grind]
  exact ⟨(mul_eq_zero.mp hs').resolve_left hn'.ne',
    by linarith, by linarith, by linarith⟩

end Site
end Fraction

end
end RateCut
