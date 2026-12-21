import Threshold.RateCombine

/-! Decoders for the four two-dimensional rank tests. -/

namespace RateCut
open Finset Function
open scoped Classical
noncomputable section

namespace Half.Chart

variable {I Q B : Type} [Fintype I] [AddCommGroup Q] {n : ℕ}
  {G : Game I} {c : Chart G n} {F : (I → Q) → B} {x y : Msg I n Q}

set_option maxHeartbeats 650000 in
lemma test_decode (hf : Valid G F) (he : c.send F x = c.send F y)
    (l : I × Bool) (d : Check) (j : Option (Fin n))
    (hz : Inside (x-y) (hide l d ∪ Set.range (testAt l d))) :
    (x-y) (testAt l d j) = 0 := by
  have hx : ∀ k, k ≠ l → get (x-y) k = 0 := by
    intro k hk
    apply get_excl hz
    intro a
    cases d <;> simp [testAt,hide,Set.mem_range,hk,hk.symm,w]
  obtain ⟨h,hp⟩ := single_clear hf he l hx
  obtain ⟨h1,h2,h3⟩ := interior_clear h
  let z := get (x-y) l
  change z (.test d j) = 0
  change Half.first z = 0 at h1
  change second z = 0 at h2
  change ∀ j, tail z j = 0 at h3
  have ht (u) (hu : u ≠ d) (j : Option (Fin n)) : z (.test u j) = 0 :=
    hz _ (by cases d <;> simp [w,hide,Set.mem_range,testAt,Ne.symm hu])
  have ho (a : Port n) (ha : w l a ∉ (hide l d ∪ Set.range (testAt l d))) :
      z a = 0 := hz _ ha
  cases j with
  | some j =>
    specialize h3 j
    cases d with
    | left => simpa [tail,ht .right (by decide),ht .link (by decide),ht .joint (by decide)] using h3
    | right => simpa [tail,ht .left (by decide),ht .link (by decide),ht .joint (by decide)] using h3
    | link => simpa [tail,ht .left (by decide),ht .right (by decide),ht .joint (by decide)] using h3
    | joint => simpa [tail,ht .left (by decide),ht .right (by decide),ht .link (by decide)] using h3
  | none =>
    cases d with
    | left =>
      have hz1 := ho .second (by simp [hide,w,testAt,Set.mem_range])
      have hz2 := ho .copy (by simp [hide,w,testAt,Set.mem_range])
      have hz3 := ho .diagonal (by simp [hide,w,testAt,Set.mem_range])
      apply Prod.ext
      · simpa [second,hz1,hz2,hz3] using congrArg Prod.fst h2
      simpa [second,hz1,hz2,hz3,ht .joint (by decide)] using congrArg Prod.snd h2
    | right =>
      have hz1 := ho .first (by simp [hide,w,testAt,Set.mem_range])
      have hz2 := ho .payload (by simp [hide,w,testAt,Set.mem_range])
      have hz3 := ho .diagonal (by simp [hide,w,testAt,Set.mem_range])
      have hz4 := ho .mate (by simp [hide,w,testAt,Set.mem_range])
      apply Prod.ext
      · simpa [Half.first,hz1,hz2,hz3,hz4] using congrArg Prod.fst h1
      simpa [Half.first,hz1,hz3,ht .joint (by decide),ht .link (by decide)] using congrArg Prod.snd h1
    | joint =>
      have hz1 := ho .first (by simp [hide,w,testAt,Set.mem_range])
      have hz2 := ho .second (by simp [hide,w,testAt,Set.mem_range])
      have hz3 := ho .diagonal (by simp [hide,w,testAt,Set.mem_range])
      apply Prod.ext
      · simpa [Half.first,hz1,hz3,ht .link (by decide),ht .right (by decide)] using congrArg Prod.snd h1
      simpa [second,hz2,hz3,ht .left (by decide)] using congrArg Prod.snd h2
    | link =>
      have hz1 := ho .first (by simp [hide,w,testAt,Set.mem_range])
      have hz2 := ho .second (by simp [hide,w,testAt,Set.mem_range])
      have hz3 := ho .mate (by simp [hide,w,testAt,Set.mem_range])
      have hj := hz none (by simp [hide,w,testAt,Set.mem_range])
      rw [hj,zero_add] at hp
      have hc : pad z = 0 := exterior_clear hp
      have hd : (z .diagonal).2 = 0 := by
        simpa [second,hz2,ht .left (by decide),ht .joint (by decide)] using congrArg Prod.snd h2
      apply Prod.ext
      · simpa [pad,hz3] using congrArg Prod.snd hc
      simpa [Half.first,hz1,hd,ht .right (by decide),ht .joint (by decide)] using congrArg Prod.snd h1

end Half.Chart

end
end RateCut
