import Threshold.RateProbes

/-! Decoding the local axes and diagonal, and the singleton requests. -/

namespace RateCut
open Finset Function
open scoped Classical
noncomputable section

namespace Half.Chart

variable {I Q B : Type} [Fintype I] [AddCommGroup Q] {n : ℕ}
  {G : Game I} {c : Chart G n} {F : (I → Q) → B} {x y : Msg I n Q}

lemma local_basis (hf : Valid G F) (he : c.send F x = c.send F y)
    (l : I × Bool)
    (hz : Inside (x-y) {none,w l .first,w l .second,w l .diagonal}) :
    let t := get (x-y) l
    t .first + t .diagonal = 0 ∧ t .second + t .diagonal = 0 := by
  have h := single_clear hf he l (fun j hj => get_excl hz (by intro a; simp [w,hj]))
  obtain ⟨h1,h2,_⟩ := interior_clear h.1
  let t := get (x-y) l
  have h₀ : t .payload = 0 := hz _ (by simp [w])
  have h₁ : t .mate = 0 := hz _ (by simp [w])
  have h₂ : t .copy = 0 := hz _ (by simp [w])
  have h₃ (d) : t (.test d none) = 0 := hz _ (by simp [w])
  change Half.first t = 0 at h1
  change second t = 0 at h2
  constructor
  · apply Prod.ext
    · simpa [Half.first,h₀,h₁,h₃] using congrArg Prod.fst h1
    simpa [Half.first,h₃] using congrArg Prod.snd h1
  · apply Prod.ext
    · simpa [second,h₂,h₃] using congrArg Prod.fst h2
    simpa [second,h₃] using congrArg Prod.snd h2

lemma solo_decode (hf : Valid G F) (he : c.send F x = c.send F y)
    (p : Wire I n) (hz : Inside (x-y) {p}) :
    (x-y) p = 0 := by
  cases p with
  | none =>
    have hx := side_clear he
    have hg (l : I × Bool) : get (x-y) l = 0 := get_excl hz (by simp [w])
    simpa [side,hg] using hx
  | some p =>
    obtain ⟨l,a⟩ := p
    change Inside (x-y) {w l a} at hz
    have h := single_clear hf he l (fun j hj => get_excl hz (by intro a; simp [w,hj]))
    obtain ⟨h1,h2,_⟩ := interior_clear h.1
    have h0 := hz none (by simp [w])
    have h3 := h.2
    rw [h0,zero_add] at h3
    let t := get (x-y) l
    have hp : pad t = 0 := exterior_clear h3
    have ht (b : Port n) (hb : b ≠ a) : t b = 0 := hz _ (by simp [w,hb])
    change Half.first t = 0 at h1
    change second t = 0 at h2
    change t a = 0
    cases a with
    | test d i =>
      exact test_decode hf he l d i fun j hj =>
        hz _ fun e => hj (.inr ⟨i,(Set.mem_singleton_iff.mp e).symm⟩)
    | payload =>
      apply Prod.ext
      · simpa [pad,ht] using congrArg Prod.fst hp
      simpa [Half.first,ht] using congrArg Prod.fst h1
    | mate =>
      apply Prod.ext
      · simpa [pad,ht] using congrArg Prod.snd hp
      simpa [Half.first,ht] using congrArg Prod.fst h1
    | copy =>
      apply Prod.ext
      · simpa [pad,ht] using congrArg Prod.fst hp
      simpa [second,ht] using congrArg Prod.fst h2
    | first =>
      apply Prod.ext
      · simpa [Half.first,ht] using congrArg Prod.fst h1
      simpa [Half.first,ht] using congrArg Prod.snd h1
    | second =>
      apply Prod.ext
      · simpa [second,ht] using congrArg Prod.fst h2
      simpa [second,ht] using congrArg Prod.snd h2
    | diagonal =>
      apply Prod.ext
      · simpa [second,ht] using congrArg Prod.fst h2
      simpa [second,ht] using congrArg Prod.snd h2

end Half.Chart

end
end RateCut
