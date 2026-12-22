import Programs.Presented

/-! The external theorem with the definition of a sofic group in its source
    (Kühne and Yashfe, Definition 2.10 and Theorem 2.11). -/

namespace RateCut.Force
open Equiv Finset Source
open scoped Classical
noncomputable section

/-- The normalized Hamming distance. -/
def hamming {n : ℕ} (σ τ : Perm (Fin n)) : ℝ := #{i | σ i ≠ τ i} / n

/-- Each finite subset has an approximate action that nearly separates its elements. -/
def SoficGroup (Γ : Type) [Group Γ] : Prop :=
  ∀ (F : Finset Γ) (ε : ℝ), 0 < ε → ∃ n : ℕ, 0 < n ∧ ∃ θ : F → Perm (Fin n),
    (∀ g h k : F, (g:Γ) * h = k → hamming (θ g * θ h) (θ k) < ε) ∧
    (∀ g : F, (g:Γ) = 1 → hamming (θ g) 1 < ε) ∧
    ∀ g h : F, g ≠ h → 1 - ε ≤ hamming (θ g) (θ h)

lemma close_of {n : ℕ} (hn : 0 < n) {σ τ : Perm (Fin n)} {ε : ℝ} (h : hamming σ τ < ε) :
    Close σ τ (ε*n) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h' := ((div_lt_iff₀ hn').mp h).le
  unfold Close err
  convert h'

theorem SoficGroup.model {Γ : Type} [Group Γ] (h : SoficGroup Γ) : Sofic Γ := by
  intro S η hη
  let F : Finset Γ := insert 1 (S ∪ (S ×ˢ S).image fun p => p.1*p.2)
  obtain ⟨n,hn,θ,mul,one,sep⟩ := h F (η/4) (by linarith)
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have inF {x : Γ} (hx : x ∈ S) : x ∈ F := by simp [F,hx]
  have inM {x y : Γ} (hx : x ∈ S) (hy : y ∈ S) : x*y ∈ F :=
    mem_insert_of_mem (mem_union_right _ (mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,rfl⟩))
  have h1 : (1:Γ) ∈ F := mem_insert_self _ _
  let f (x : Γ) : Perm (Fin n) := if x = 1 then 1 else if hx : x ∈ F then θ ⟨x,hx⟩ else 1
  have near {x : Γ} (hx : x ∈ F) : Close (f x) (θ ⟨x,hx⟩) (η/4*n) := by
    by_cases e : x = 1
    · have := (close_of hn (one ⟨x,hx⟩ e)).symm
      simpa [f,e] using this
    have e' : f x = θ ⟨x,hx⟩ := (ite_eq_right e).trans (dite_eq_left hx)
    rw [e']
    exact Close.refl _ (by positivity)
  refine ⟨n,hn,f,ite_eq_left rfl,?_,?_⟩
  · intro x hx y hy
    have a := (near (inF hx)).mul (near (inF hy))
    have b := close_of hn (mul ⟨x,inF hx⟩ ⟨y,inF hy⟩ ⟨x*y,inM hx hy⟩ rfl)
    exact ((a.trans b).trans (near (inM hx hy)).symm).weaken (by linarith)
  intro x hx hne
  have s := sep ⟨x,inF hx⟩ ⟨1,h1⟩ (fun e => hne (congrArg Subtype.val e))
  have a := close_of hn (one ⟨1,h1⟩ rfl)
  have e' : f x = θ ⟨x,inF hx⟩ := (ite_eq_right hne).trans (dite_eq_left (inF hx))
  rw [e']
  have cover : (univ : Finset (Fin n)).filter
      (fun i => θ ⟨x,inF hx⟩ i ≠ θ ⟨1,h1⟩ i) ⊆ (fixed (θ ⟨x,inF hx⟩))ᶜ ∪ err (θ ⟨1,h1⟩) 1 := by
    intro i hi
    simp only [mem_filter,mem_univ,true_and,fixed,err,mem_union,mem_compl] at hi ⊢
    by_contra hc
    push Not at hc
    exact hi (hc.1.trans hc.2.symm)
  have c := (card_le_card cover).trans (card_union_le _ _)
  have d := card_add_card_compl (fixed (θ ⟨x,inF hx⟩))
  rw [Fintype.card_fin] at d
  unfold hamming at s
  rw [le_div_iff₀ hn'] at s
  unfold Close at a
  have c' : ((#{i | θ ⟨x,inF hx⟩ i ≠ θ ⟨1,h1⟩ i} : ℕ):ℝ) ≤
      #(fixed (θ ⟨x,inF hx⟩))ᶜ + #(err (θ ⟨1,h1⟩) 1) := by exact_mod_cast c
  have d' : (#(fixed (θ ⟨x,inF hx⟩)):ℝ) + #(fixed (θ ⟨x,inF hx⟩))ᶜ = n := by exact_mod_cast d
  nlinarith

/-- Kühne and Yashfe, Theorem 2.11. There is a finitely presented, torsion-free, sofic group
    with an undecidable word problem. -/
def GroupTheorem : Prop := ∃ (n : ℕ) (rels : Set (FreeGroup (Fin n))), rels.Finite ∧
  Cert.Separate.TorsionFree (PresentedGroup rels) ∧
  SoficGroup (PresentedGroup rels) ∧
  ¬ ComputablePred fun w : List (Fin n × Bool) =>
    PresentedGroup.mk rels (FreeGroup.mk w) = 1

theorem GroupTheorem.hard : GroupTheorem → HardGroup := by
  rintro ⟨n,rels,finite,free,sofic,undecidable⟩
  exact ⟨n,rels,finite,free,sofic.model,undecidable⟩

end
end RateCut.Force
