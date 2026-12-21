import Threshold.RateSites

/-! The anchor separation and upper bounds for each old-message path. -/

namespace RateCut
open Finset Function
open scoped Classical
noncomputable section

namespace Fraction
variable {a b c d x y z n : ℕ} {V W : Type} {r : ℝ}

namespace Site
variable {G : Graph} {f : Box (Site G.D n) r}

lemma unit (hf : Satisfies (scheme G n) a b 1 f) (p : Site G.D n) :
    f.g {p} = 1 := hf.one p

lemma anchor (hf : Satisfies (scheme G n) a b 1 f) (hs : 0 ≤ slack a b r) :
    2*(b:ℝ)-2 ≤ b*f.g (T G.D n) := by
  have ht : f.g {tip,top (Fin.last 2)} = 2 := by
    have h : f.g {tip,top (Fin.last 2)} = f.g {top (Fin.last 2)}+1 := hf.demand tip
    rw [h,unit hf]; norm_num
  have hw := walk (n:=2) b 1 top tip ht (fun _ => hf.one _) (by
    intro i
    have h : b*f.g {top i.castSucc,top i.succ} + slack a b r ≤ (b:ℝ)+(↑(1:ℕ)) :=
      hf.test (.roof i)
    linarith)
  unfold T
  norm_num at hw
  linarith

lemma chain (hf : Satisfies (scheme G n) a b 1 f) (i : G.D) (t : Bool) (j : Fin (n+1)) :
    ∃ S : Set (Site G.D n), row i t 0 ∈ S ∧ row i t j ∈ S ∧
       (0 < j.val → top 0 ∈ S) ∧ (0 < j.val → j.val = n → tip ∈ S) ∧
       b*f.g S + (j.val:ℝ) * slack a b r ≤ (b:ℝ) + j.val := by
  induction j using Fin.induction with
  | zero =>
    refine ⟨{row i t 0},by simp,by simp,by simp,by simp,?_⟩
    rw [unit hf]; simp
  | succ j ih =>
    obtain ⟨S,h0,h1,h2,_,hr⟩ := ih
    let A := list (.link i t j)
    have hm : row i t j.castSucc ∈ A := .inl (.inl rfl)
    refine ⟨S ∪ A,.inl h0,.inr (.inl (.inr rfl)),?_,?_,?_⟩
    · intro _
      by_cases hz : j.val = 0
      · exact .inr (.inr (.inl ⟨hz,rfl⟩))
      exact .inl (h2 (by rw [Fin.val_castSucc]; omega))
    · intro _ e
      exact .inr (.inr (.inr ⟨e,rfl⟩))
    have hv := f.merge S A (U:=S ∪ A) (T:={row i t j.castSucc}) Set.Subset.rfl
      (Set.singleton_subset_iff.mpr ⟨h1,hm⟩)
    rw [unit hf] at hv
    have ha : b*f.g A + slack a b r ≤ (b:ℝ)+(↑(1:ℕ)) := hf.test (.link i t j)
    rw [Fin.val_castSucc] at hr
    rw [Fin.val_succ,Nat.cast_add,Nat.cast_one]
    norm_num at ha
    linarith only [ha,hr,mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg b)]

lemma line (hf : Satisfies (scheme G n) a b 1 f) (hn : 0 < n) (i : G.D) (t : Bool) :
    b*f.g (T G.D n ∪ {row i t 0,row i t (Fin.last n)}) + n*slack a b r ≤ (b:ℝ)+n := by
  obtain ⟨S,h0,h1,h2,h3,h⟩ := chain hf i t (Fin.last n)
  rw [Fin.val_last] at h h2 h3
  have hs : T G.D n ∪ {row i t 0,row i t (Fin.last n)} ⊆ S := by
    simp [T,Set.insert_subset_iff,h0,h1,h2 hn,h3 hn rfl]
  exact (add_le_add_left (mul_le_mul_of_nonneg_left (f.mono hs) (Nat.cast_nonneg b)) _).trans h

end Site
end Fraction

end
end RateCut
