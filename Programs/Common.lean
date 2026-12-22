import Programs.Cone

/-! Three sets with vanishing conditional mutual informations have a common observation. -/

namespace RateCut.Force
open Finset Function
open scoped Classical
noncomputable section

variable {I : Type}

/-- Regularize a lifted family without leaving the image of the lift. -/
lemma refine_lift [Finite I] {Q : Type} {A : Set I} (w : (I → Q) → A → Q)
    {t : Finset (I → Q)} (ht : t.Nonempty) :
    ∃ t' ⊆ t, ∃ M : ℕ, 0 < M ∧ t'.Nonempty ∧ #t ≤ M * #t' ∧
      Regular (t'.image (lift A w)) (4*M) ∧
      Real.log M ≤ Nat.card (Set (Option I)) * Real.log (2*Real.log #t + 1) := by
  have := Fintype.ofFinite I
  let m := Nat.log 2 #t + 1
  let K := Fintype.card (Set (Option I))
  have hcard : #(t.image (lift A w)) = #t := card_image_of_injective _ (lift_inj A w)
  obtain ⟨s,hs,hn,hc,reg⟩ := regularize (c:=2) (m:=m) (ht.image (lift A w)) one_lt_two (by
    rw [hcard]
    exact Nat.lt_pow_succ_log_self one_lt_two _)
  let t' := t.filter fun x => lift A w x ∈ s
  have he : t'.image (lift A w) = s := by
    ext y
    simp only [t',mem_image,mem_filter]
    constructor
    · rintro ⟨x,⟨-,hx⟩,rfl⟩
      exact hx
    intro hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp (hs hy)
    exact ⟨x,⟨hx,hy⟩,rfl⟩
  have hc' : #t' = #s := by rw [← he,card_image_of_injective _ (lift_inj A w)]
  refine ⟨t',filter_subset ..,m^K,by positivity,?_,?_,?_,?_⟩
  · apply card_pos.mp
    rw [hc']
    exact card_pos.mpr hn
  · rw [hc',← hcard]
    exact hc
  · convert reg using 1
    rw [← he]
    congr!
  rw [Nat.cast_pow,Real.log_pow,Nat.card_eq_fintype_card]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply Real.log_le_log (by positivity)
  have hp : (0:ℝ) < #t := by exact_mod_cast card_pos.mpr ht
  have h1 : ((2:ℝ)^(Nat.log 2 #t)) ≤ #t := by
    exact_mod_cast Nat.pow_log_le_self 2 (card_pos.mpr ht).ne'
  have h2 := Real.log_le_log (by positivity) h1
  rw [Real.log_pow] at h2
  have h3 : (1/2:ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h4 : (Nat.log 2 #t:ℝ) * (1/2) ≤ Nat.log 2 #t * Real.log 2 :=
    mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)
  change ((Nat.log 2 #t + 1 : ℕ):ℝ) ≤ _
  push_cast
  linarith

/-- What one extended profile satisfies, up to a small error. -/
structure Step (f : Set I → ℝ) (A Y : Set I) (δ : ℝ) (v : Set (Option I) → ℝ) : Prop where
  old : ∀ S, |v (some '' S) - f S| ≤ δ
  new : v {none} ≤ f A + f Y - f (A ∪ Y) + δ
  both : ∀ U ⊆ Y, v (insert none (some '' U)) ≤ v {none} + f (A ∪ U) - f A + δ

/-- One extension of one regular family. -/
lemma extend [Finite I] {f : Set I → ℝ} (h : Lim f) (A Y : Set I) {δ : ℝ} (hδ : 0 < δ) :
    ∃ v, Good v δ ∧ (∀ S, v S ≤ f A + f Y + f Set.univ + 1 + 4*δ) ∧ Step f A Y δ v := by
  let K : ℝ := Nat.card (Set (Option I))
  have hf : 0 ≤ f Set.univ := h.empty ▸ h.mono (Set.empty_subset _)
  obtain ⟨N₀,hN₀⟩ := small (show 0 < δ/16 by positivity)
    (show 0 ≤ 2*(f Set.univ+1) by positivity) (show 0 ≤ K from Nat.cast_nonneg _)
  let M₀ := max N₀ (max 1 (64/δ))
  have hM : 0 < M₀ := lt_of_lt_of_le one_pos ((le_max_left _ _).trans (le_max_right _ _))
  obtain ⟨u,⟨Q,s,N,r,hs,hN,h1,hr,reg,hl,hu⟩,hd⟩ := h (min 1 (min (δ/16) (1/M₀))) (by positivity)
  have hc1 : 1/M₀ * N ≥ 1 := h1.trans (mul_le_mul_of_nonneg_right
    ((min_le_right _ _).trans (min_le_right _ _)) hN.le)
  have hNM : M₀ ≤ N := by
    rw [ge_iff_le,one_div_mul_eq_div,le_div_iff₀ hM] at hc1
    linarith
  have hN0 := hN₀ N ((le_max_left _ _).trans hNM) hN.le
  have hNδ : 64/δ ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hNM
  have hNδ' : 64 ≤ δ*N := by rwa [div_le_iff₀ hδ,mul_comm] at hNδ
  have hlr : Real.log r ≤ δ/16*N := hl.trans (mul_le_mul_of_nonneg_right
    ((min_le_right _ _).trans (min_le_left _ _)) hN.le)
  have hd' : ∀ S, |u S - f S| ≤ δ/16 := fun S => (hd S).trans
    ((min_le_right _ _).trans (min_le_left _ _))
  have hd1 : u Set.univ ≤ f Set.univ + 1 := by
    have := (abs_le.mp ((hd Set.univ).trans (min_le_left _ _))).2
    linarith
  -- logarithms of sizes against the limit
  have lo (S : Set I) : f S * N - δ/16*N ≤ Real.log (size s S) := by
    have := (abs_le.mp (hd' S)).1
    rw [hu,neg_le_sub_iff_le_add,← sub_le_iff_le_add,le_div_iff₀ hN] at this
    linarith
  have up (S : Set I) : Real.log (size s S) ≤ f S * N + δ/16*N := by
    have := (abs_le.mp (hd' S)).2
    rw [hu,sub_le_iff_le_add,div_le_iff₀ hN] at this
    linarith
  obtain ⟨t,w,hts,hst,hw,hU⟩ := covering reg hr hs A Y
  have hsp : 0 < #s := card_pos.mpr hs
  have ht : t.Nonempty := card_pos.mp (by omega)
  obtain ⟨t',htt,M,hMp,hn,hc,reg',hlM⟩ := refine_lift w ht
  have hT := hn.image (lift A w)
  have hts' := htt.trans hts
  have h4 : Real.log 4 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 4/Real.exp 1 by positivity)
    rw [Real.log_div (by norm_num) (Real.exp_pos 1).ne',Real.log_exp] at this
    have h2 : 4/Real.exp 1 ≤ 2 := by
      rw [div_le_iff₀ (Real.exp_pos 1)]
      linarith [Real.add_one_le_exp (1:ℝ)]
    linarith
  have hlM' : Real.log M ≤ δ/16*N := by
    refine hlM.trans (le_trans ?_ hN0)
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    have htp : (0:ℝ) < #t := by exact_mod_cast card_pos.mpr ht
    have hls : Real.log #t ≤ (f Set.univ+1)*N := by
      have h2 : Real.log #t ≤ Real.log (size s Set.univ) := by
        rw [size_all]
        exact Real.log_le_log htp (by exact_mod_cast card_le_card hts)
      rw [hu,div_le_iff₀ hN] at hd1
      linarith
    have h0 : 0 ≤ Real.log #t := Real.log_natCast_nonneg _
    apply Real.log_le_log (by positivity)
    linarith
  have hr' : (r:ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  have hM' : (M:ℝ) ≠ 0 := by exact_mod_cast hMp.ne'
  have hp (S : Set I) : (size s S:ℝ) ≠ 0 := by exact_mod_cast (size_pos hs S).ne'
  let v (S : Set (Option I)) := Real.log (size (t'.image (lift A w)) S) / N
  have hvN (S : Set (Option I)) : v S * N = Real.log (size (t'.image (lift A w)) S) :=
    div_mul_cancel₀ _ hN.ne'
  have hsome (S : Set I) : v (some '' S) * N = Real.log (size t' S) := by rw [hvN,size_some]
  have hnone (S : Set I) : v (insert none (some '' S)) * N =
      Real.log (num t' fun x => (w x,look S x)) := by rw [hvN,size_none]
  have hzero : v {none} * N = Real.log (num t' w) := by
    have h := hnone ∅
    rw [Set.image_empty,insert_empty_eq] at h
    rw [h]
    congr 2
    apply image_card
    intro x y
    rw [Prod.mk_inj,look_eq (J:=(∅:Set I))]
    simp
  have hnp {P : Type} (g : (I → Q) → P) : (0:ℝ) < num t' g := by
    exact_mod_cast card_pos.mpr (hn.image g)
  have scale {x y : ℝ} (hxy : x*N ≤ y*N) : x ≤ y := le_of_mul_le_mul_right hxy hN
  have hu1 (S : Set I) : Real.log (size t' S) ≤ Real.log (size s S) :=
    Real.log_le_log (hnp _) (by exact_mod_cast card_le_card (image_subset_image hts'))
  have new : v {none} ≤ f A + f Y - f (A ∪ Y) + δ/2 := by
    apply scale
    rw [hzero]
    have h2 : (num t' w:ℝ) * size s (A ∪ Y) ≤ 4 * r * (size s Y * size s A) := by
      exact_mod_cast (Nat.mul_le_mul_right _ (card_le_card (image_subset_image htt))).trans hw
    have h3 := Real.log_le_log (mul_pos (hnp _) (by exact_mod_cast size_pos hs _)) h2
    rw [Real.log_mul (hnp _).ne' (hp _),Real.log_mul (by positivity) (mul_ne_zero (hp _) (hp _)),
      Real.log_mul (by norm_num) hr',Real.log_mul (hp _) (hp _)] at h3
    linarith [lo (A ∪ Y),up A,up Y]
  have both (U : Set I) (hUY : U ⊆ Y) :
      v (insert none (some '' U)) ≤ v {none} + f (A ∪ U) - f A + δ/2 := by
    apply scale
    have h2 : (num t' (fun x => (w x,look U x)):ℝ) * size s A ≤
        num t' w * (r * size s (A ∪ U)) := by exact_mod_cast hU t' htt U hUY
    have h3 := Real.log_le_log (mul_pos (hnp _) (by exact_mod_cast size_pos hs _)) h2
    rw [Real.log_mul (hnp _).ne' (hp _),Real.log_mul (hnp _).ne' (mul_ne_zero hr' (hp _)),
      Real.log_mul hr' (hp _)] at h3
    have he : (v {none} + f (A ∪ U) - f A + δ/2)*N =
        v {none}*N + f (A ∪ U)*N - f A*N + δ/2*N := by ring
    rw [he,hzero,hnone]
    linarith [lo A,up (A ∪ U)]
  have old (S : Set I) : |v (some '' S) - f S| ≤ δ/2 := by
    rw [abs_le]
    constructor
    · suffices f S - δ/2 ≤ v (some '' S) by linarith
      apply scale
      have h2 : #s ≤ (4*M) * #t' := by
        calc
          _ ≤ 4 * #t := hst
          _ ≤ 4 * (M * #t') := Nat.mul_le_mul_left _ hc
          _ = _ := by ring
      have h3 : (size s S:ℝ) ≤ 4*M*r*size t' S := by
        exact_mod_cast dense_size reg hts' h2 hs S
      have h5 := Real.log_le_log (by exact_mod_cast size_pos hs S) h3
      have h6 : (0:ℝ) < size t' S := hnp _
      rw [Real.log_mul (by positivity) h6.ne',Real.log_mul (by positivity) hr',
        Real.log_mul (by norm_num) hM'] at h5
      rw [hsome,sub_mul]
      linarith [lo S]
    suffices v (some '' S) ≤ f S + δ/2 by linarith
    apply scale
    rw [hsome,add_mul]
    have : δ/16*N ≤ δ/2*N := by nlinarith
    linarith [up S,hu1 S]
  have good : Good v δ := by
    refine ⟨_,_,N,4*M,hT,hN,by linarith,by omega,reg',?_,fun _ => rfl⟩
    push_cast
    rw [Real.log_mul (by norm_num) hM']
    linarith
  refine ⟨v,good,?_,?_,by linarith,fun U hUY => by linarith [both U hUY]⟩
  · intro S
    have hS : S ⊆ insert none (some '' Set.univ) := by
      rintro (_|i) _ <;> simp
    have h2 := good.mono hS
    have h3 := good.sub {none} (some '' Set.univ)
    rw [← Set.insert_eq] at h3
    have h6 := good.nonneg ({none} ∩ some '' Set.univ)
    have h7 := (abs_le.mp (old Set.univ)).2
    have h8 : 0 ≤ f (A ∪ Y) := h.empty ▸ h.mono (Set.empty_subset _)
    linarith
  exact fun S => (old S).trans (by linarith)

/-- The extension for limits. -/
theorem Lim.extend [Finite I] {f : Set I → ℝ} (h : Lim f) (A Y : Set I) :
    ∃ g : Set (Option I) → ℝ, Lim g ∧ (∀ S, g (some '' S) = f S) ∧
      g {none} ≤ f A + f Y - f (A ∪ Y) ∧
      ∀ U ⊆ Y, g (insert none (some '' U)) ≤ g {none} + f (A ∪ U) - f A := by
  obtain ⟨g,hg⟩ := compact (C:=f A + f Y + f Set.univ + 5)
    (fun δ v => Step f A Y δ v) (fun δ hδ => by
      obtain ⟨v,hv,hb,hs⟩ := Force.extend h A Y (show 0 < min δ 1 by positivity)
      have h1 := min_le_left δ 1
      have h2 := min_le_right δ 1
      refine ⟨v,?_,fun S => by linarith [hb S],fun S => (hs.old S).trans h1,
        by linarith [hs.new],fun U hU => by linarith [hs.both U hU]⟩
      obtain ⟨Q,s,N,r,hs,hN,h3,hr,reg,hl,hu⟩ := hv
      have := mul_le_mul_of_nonneg_right h1 hN.le
      exact ⟨Q,s,N,r,hs,hN,h3.trans this,hr,reg,hl.trans this,hu⟩)
  refine ⟨g,?_,?_,?_,?_⟩
  · intro δ hδ
    obtain ⟨δ',h0,hle,u,⟨Q,s,N,r,hs,hN,h3,hr,reg,hl,hu⟩,-,hd⟩ := hg δ hδ
    have := mul_le_mul_of_nonneg_right hle hN.le
    exact ⟨u,⟨Q,s,N,r,hs,hN,h3.trans this,hr,reg,hl.trans this,hu⟩,hd⟩
  · intro S
    apply eq_of_abs_sub_le_all
    intro ε he
    obtain ⟨δ',h0,hle,u,-,hs,hd⟩ := hg (ε/2) (by positivity)
    have h1 := abs_le.mp (hs.old S)
    have h2 := abs_le.mp (hd (some '' S))
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  · apply le_of_forall_pos_le_add
    intro ε he
    obtain ⟨δ',h0,hle,u,-,hs,hd⟩ := hg (ε/2) (by positivity)
    have h2 := abs_le.mp (hd {none})
    linarith [hs.new]
  intro U hU
  apply le_of_forall_pos_le_add
  intro ε he
  obtain ⟨δ',h0,hle,u,-,hs,hd⟩ := hg (ε/3) (by positivity)
  have h1 := abs_le.mp (hd {none})
  have h2 := abs_le.mp (hd (insert none (some '' U)))
  linarith [hs.both U hU]

/-- Three sets with vanishing conditional mutual informations have a common observation. -/
theorem Lim.common [Finite I] {f : Set I → ℝ} (h : Lim f) {A B C : Set I}
    (ha : f (A ∪ B) + f (A ∪ C) ≤ f A + f (A ∪ (B ∪ C)))
    (hb : f (A ∪ B) + f (B ∪ C) ≤ f B + f (A ∪ (B ∪ C)))
    (hc : f (A ∪ C) + f (B ∪ C) ≤ f C + f (A ∪ (B ∪ C))) :
    ∃ g : Set (Option I) → ℝ, Lim g ∧ (∀ S, g (some '' S) = f S) ∧
      g (insert none (some '' A)) = f A ∧ g (insert none (some '' B)) = f B ∧
      g (insert none (some '' C)) = f C ∧ g {none} = f A + f B - f (A ∪ B) := by
  obtain ⟨g,hg,old,new,both⟩ := h.extend A (B ∪ C)
  have ge (S : Set I) : f S ≤ g (insert none (some '' S)) :=
    old S ▸ hg.mono (Set.subset_insert _ _)
  have hB := both B Set.subset_union_left
  have hC := both C Set.subset_union_right
  have hBC := both (B ∪ C) subset_rfl
  have low := ge (B ∪ C)
  have join (S T : Set I) : g (insert none (some '' (S ∪ T))) + g (insert none (some '' (S ∩ T)))
      ≤ g (insert none (some '' S)) + g (insert none (some '' T)) := by
    refine le_trans (le_of_eq ?_) (hg.sub _ _)
    congr 2
    · rw [Set.image_union]
      ext x
      simp only [Set.mem_insert_iff,Set.mem_union]
      tauto
    rw [Set.image_inter (Option.some_injective I),Set.insert_inter_distrib]
  -- a set that contains `B` already determines the new coordinate
  have eB : g (insert none (some '' B)) = f B := le_antisymm (by linarith) (ge B)
  have eC : g (insert none (some '' C)) = f C := le_antisymm (by linarith) (ge C)
  have wide {S T : Set I} (hST : S ⊆ T) (e : g (insert none (some '' S)) = f S) :
      g (insert none (some '' T)) ≤ f T := by
    have h1 := hg.sub (insert none (some '' S)) (some '' T)
    have h2 : insert none (some '' S) ∪ some '' T = insert none (some '' T) := by
      rw [Set.insert_union,← Set.image_union,Set.union_eq_self_of_subset_left hST]
    have h3 := hg.mono (Set.subset_inter (Set.subset_insert none (some '' S)) (Set.image_mono hST))
    rw [old] at h3
    rw [h2,old T,e] at h1
    linarith
  have hAB := wide (show B ⊆ A ∪ B from Set.subset_union_right) eB
  have hAC := wide (show C ⊆ A ∪ C from Set.subset_union_right) eC
  have hA := join (A ∪ B) (A ∪ C)
  rw [← Set.union_union_distrib_left] at hA
  have hA' : g (insert none (some '' A)) ≤ g (insert none (some '' ((A ∪ B) ∩ (A ∪ C)))) :=
    hg.mono (Set.insert_subset_insert (Set.image_mono
      (Set.subset_inter Set.subset_union_left Set.subset_union_left)))
  have hA2 := ge (A ∪ (B ∪ C))
  have eA : g (insert none (some '' A)) = f A := le_antisymm (by linarith) (ge A)
  refine ⟨g,hg,old,eA,eB,eC,?_⟩
  have last := join A B
  have le1 : g {none} ≤ g (insert none (some '' (A ∩ B))) := hg.mono (by simp)
  have := ge (A ∪ B)
  apply le_antisymm <;> linarith

end
end RateCut.Force
