import Threshold.RateUniversal

/-! A pair in a forced set must have a missing direction. If both
    receivers know the other, a single sum can conceal both letters. -/
namespace RateCut.Fraction
open scoped Classical
noncomputable section
variable {G : Graph} {i j : G.D}

def mergePair (G : Graph) (i j : G.D) (x : G.D → ℕ) :=
  (x i+x j,fun k => if k = i ∨ k = j then 0 else x k)

lemma merge_valid (hi : i ∉ G.miss j) (hj : j ∉ G.miss i) (hne : i ≠ j) :
    Valid (single G.miss) (mergePair G i j) := by
  rintro k J _ (rfl : J = G.miss k) x y he hz
  have hs : x i+x j = y i+y j := congrArg Prod.fst he
  by_cases hki : k = i
  · subst k
    have h := look_eq.mp hz j (by simp [hne.symm,hj])
    omega
  by_cases hkj : k = j
  · subst k
    have h := look_eq.mp hz i (by simp [hne,hi])
    omega
  simpa [mergePair,hki,hkj] using congrFun (congrArg Prod.snd he) k

lemma Forces.pair {S T : Set G.D} (h : Forces G S T) (hi : i ∈ S) (hj : j ∈ S)
    (ht : i ∈ T) (hne : i ≠ j) : i ∈ G.miss j ∨ j ∈ G.miss i := by
  by_contra! hn
  let f := mergePair G i j
  let x (k : G.D) := if k = i then 1 else 0
  let y (k : G.D) := if k = j then 1 else 0
  have he : f x = f y := by
    refine Prod.ext ?_ ?_
    · simp [f,mergePair,x,y,hne,hne.symm]
    funext k
    by_cases e : k = i ∨ k = j
    · simp [f,mergePair,e]
    simp [f,mergePair,x,y,(not_or.mp e).1,(not_or.mp e).2]
  have ha : Apart S x y := by
    intro k hk
    simp [x,y,show k ≠ i from fun e => hk (e.symm ▸ hi),
      show k ≠ j from fun e => hk (e.symm ▸ hj)]
  have bad := h (merge_valid hn.1 hn.2 hne) he ha i ht
  simp [x,y,hne] at bad

namespace Layout
variable {n : ℕ} {H : Graph} (L : Layout G H.miss n)

/-- Each old coordinate in a position is missing to or from every old
    coordinate at a directed neighbor, and also across the same slot. -/
lemma old_pair {p q : H.D} (e : q ∈ H.miss p ∨ q = p)
    (hi : Sum.inr i ∈ L.col p) (hj : Sum.inr j ∈ L.col q) (hne : i ≠ j) :
    i ∈ G.miss j ∨ j ∈ G.miss i := by
  obtain ⟨_,S,T,hst,hs,ht⟩ := L.route p
  exact hst.pair (hs p (.inl rfl) i hi) (hs q e.symm j hj) (ht i hi) hne

end Layout
end
end RateCut.Fraction
