import Threshold.RankExtract
import Threshold.RateRepeat

/-! Select a copy after passing to the limiting box. Earlier copies
    are contracted. Every demand in the selected copy loses zero rank. -/
namespace RateCut.Board
open Block
open scoped Classical
noncomputable section

variable {Ω : Type 1} {κ : Ω → Type} [∀ a, Field (κ a)]
    {n : ℕ} {G : Board} {r : ℝ}

lemma one_copy (hn : 0 < n) (f : Box (Fin n × G.D) (n*r))
    (hf : f.Meets (G.Many n)) :
    ∃ (ι : G.D → Fin n × G.D) (T : Set (Fin n × G.D)), Payload G.game r 1 ι T f ∧
      ∀ i, f.g (insert (ι i) T) = f.g T + 1 := by
  let A (m : ℕ) : Set (Fin n × G.D) := {x | x.1.val < m}
  have pick : ∃ j : Fin n, f.g (A (j.val+1)) ≤ f.g (A j.val) + r := by
    by_contra! h
    have ht (m : ℕ) (hm : m < n) : ((m:ℝ)+1)*r < f.g (A (m+1)) := by
      induction m with
      | zero =>
        simpa only [A,Fin.val_mk,Nat.cast_zero,zero_add,one_mul,not_lt_zero,
          Set.ofPred_false,f.zero] using h ⟨0,hm⟩
      | succ m ih =>
        have hj : f.g (A (m+1))+r < f.g (A (m+1+1)) := h ⟨m+1,hm⟩
        rw [Nat.cast_succ,add_mul,one_mul]
        exact lt_trans (add_lt_add_left (ih (by omega)) r) hj
    have h' := ht (n-1) (by omega)
    rw [← Nat.cast_succ,show (n-1).succ = n by omega,Nat.sub_add_cancel hn] at h'
    exact (not_lt_of_ge (f.cap _)) h'
  obtain ⟨j,hj⟩ := pick
  let ι (i : G.D) := (j,i)
  have need (i J) (hi : i ∉ J) (hg : G.game i J) :
      f.g (insert (ι i) (A j.val ∪ ι '' J)) = f.g (A j.val ∪ ι '' J) + 1 := by
    refine f.lower (hf _ _ (by simp [others,hi]) (Many.mk i J j hi hg)) ?_
    rintro x (h|⟨u,hu,rfl⟩)
    · exact Or.inl (fun he => (Nat.ne_of_lt h) (congrArg Fin.val he))
    · exact Or.inr hu
  refine ⟨ι,A j.val,⟨?_,fun i J hi hg => (need i J hi hg).ge⟩,?_⟩
  · rw [one_mul]
    apply le_trans _ hj
    apply f.mono
    rintro x (h|⟨i,rfl⟩)
    · exact Nat.lt_succ_of_lt h
    · exact Nat.lt_succ_self _
  intro i
  obtain ⟨J,hi,hg⟩ := G.ok i
  exact f.lower (need i J hi hg) Set.subset_union_left

theorem extract_copies (hn : 0 < n) (hr : 0 ≤ r)
    (p : Family κ (G.repeatGame n).game (n*r)) : Family κ G.game r :=
  extract_at hr zero_lt_one (one_copy hn) p

end
end RateCut.Board
