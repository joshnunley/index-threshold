import Programs.Paths
import Edge.Diagram
import Threshold.RateOperational

/-! A rate of six for the graph of a diagram gives a closed space with the decoding rules of the
    diagram, in which the data and the masks are independent units. -/

namespace RateCut.Force
open Finset Source Mark
open scoped Classical
noncomputable section

variable {L P Q : Type} [Fintype L] [Fintype P] {D : Diagram L P Q}

lemma lim_of_limit {I : Type} [Fintype I] {G : Game I} {r : ℝ} (l : Limit G r) : Lim l.h := by
  intro δ hδ
  obtain ⟨k,hk⟩ := exists_nat_gt (3/δ)
  obtain ⟨m,hm,s,hs⟩ := l.near δ hδ k
  have hm0 : 0 < m := by omega
  have hmδ : 3 ≤ δ*m := by
    have h1 : (k:ℝ) < m := by exact_mod_cast hm
    have := (div_lt_iff₀ hδ).mp (hk.trans h1)
    linarith
  have hq : (2:ℝ) ≤ Fintype.card s.Q := by exact_mod_cast s.big
  have hl : 1/2 ≤ Real.log (Fintype.card s.Q) := by
    have := Real.log_le_log two_pos hq
    linarith [Real.log_two_gt_d9]
  refine ⟨H s.words,⟨_,s.words,m*Real.log (Fintype.card s.Q),Fintype.card s.Q^3,s.ne,
    by positivity,?_,pow_pos (by have := s.big; omega) _,s.reg,?_,fun S => ?_⟩,fun S => (hs S).le⟩
  · calc
      (1:ℝ) ≤ 3*(1/2) := by norm_num
      _ ≤ (δ*m)*Real.log (Fintype.card s.Q) := mul_le_mul hmδ hl (by norm_num) (by positivity)
      _ = _ := by ring
  · rw [Nat.cast_pow,Real.log_pow]
    calc
      _ ≤ (δ*m)*Real.log (Fintype.card s.Q) := by
        apply mul_le_mul_of_nonneg_right _ (by linarith)
        exact_mod_cast hmδ
      _ = _ := by ring
  unfold H vol
  rw [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,Real.log_pow]

/-- The rules hold in a space. The data and masks have full rank because the total is large. -/
structure Rules (X : Space) (D : Diagram L P Q) (ι : Mark L P → ℕ) : Prop where
  unit : ∀ m, X.F {ι m} ≤ 1
  want : ∀ {i S}, D.Want i S → i ∉ S → ∀ {A}, (∀ m ∈ S, X.Cl A (ι m)) → X.Cl A (ι i)
  total : (Fintype.card (Mark L P):ℝ) - 6 ≤ X.F (univ.image ι)

theorem rules (h : D.board.atMost 6) : ∃ (X : Space) (ι : Mark L P → ℕ), Rules X D ι := by
  obtain ⟨l⟩ := (Broadcast.possible (G:=D.game) h).limit
  let c := Fintype.equivFin (Mark L P)
  let ι (m : Mark L P) : ℕ := (c m).val
  have inj : Function.Injective ι := fun x y e => c.injective (Fin.ext e)
  let f (S : Set ℕ) : ℝ := l.h {m | ι m ∈ S}
  have on : On (Fintype.card (Mark L P)) f := by
    have := (lim_of_limit l).comap c.symm
    unfold On
    convert this using 2 with S
    apply congrArg l.h
    ext m
    simp only [Set.mem_ofPred_eq,Set.mem_image]
    constructor
    · rintro ⟨i,hi,he⟩
      exact ⟨i,hi,by rw [show i = c m from Fin.ext he,Equiv.symm_apply_apply]⟩
    rintro ⟨i,hi,rfl⟩
    exact ⟨i,hi,by simp [ι]⟩
  obtain ⟨X,hX⟩ := saturate on
  have val (S : Finset (Mark L P)) : X.F (S.image ι) = l.h ↑S := by
    rw [hX _ (by
      intro x hx
      obtain ⟨m,_,rfl⟩ := mem_image.mp (mem_coe.mp hx)
      exact (c m).isLt)]
    apply congrArg l.h
    ext m
    simp only [coe_image,Set.mem_ofPred_eq,inj.mem_set_image]
  refine ⟨X,ι,?_,?_,?_⟩
  · intro m
    have h1 := l.unit m ∅
    have h2 := val {m}
    rw [image_singleton,coe_singleton] at h2
    rw [h2]
    simpa [l.empty] using h1
  · intro i S w hi A hA
    refine Space.cut (B:=(univ.filter (· ∈ S)).image ι) ?_ ?_
    · intro b hb
      obtain ⟨m,hm,rfl⟩ := mem_image.mp hb
      exact hA m (mem_filter.mp hm).2
    have h1 := l.recovers (i:=i) (J:=(insert i S)ᶜ) (by simp) ⟨S,w,hi,rfl⟩
    rw [compl_compl,show (insert i (insert i S)ᶜ)ᶜ = S by
      ext x
      simp only [Set.mem_compl_iff,Set.mem_insert_iff]
      constructor
      · intro h
        push Not at h
        exact h.2.resolve_left h.1
      intro hx
      push Not
      exact ⟨fun e => hi (e ▸ hx),.inr hx⟩] at h1
    unfold Space.Cl
    rw [← image_insert,val,val]
    apply le_of_eq
    push_cast
    simp only [mem_univ,true_and]
    exact h1.symm
  rw [val,coe_univ]
  exact l.dense

namespace Rules
variable {X : Space} {ι : Mark L P → ℕ} (h : Rules X D ι) {A : Finset ℕ}

/-- The independent positions. -/
abbrev Base (L P : Type) := (Node × L) ⊕ P

def place : Base L P → Mark L P := Sum.elim (fun p => datum p.1 p.2) mask

variable (ι) in
/-- The observations at a set of independent positions. -/
def at' (S : Finset (Base L P)) : Finset ℕ := S.image (ι ∘ place)

variable (X ι) in
def mu (S : Finset (Base L P)) : ℝ := X.F (at' ι S)

omit [Fintype L] [Fintype P] in
lemma at_mem {S : Finset (Base L P)} {b : Base L P} (hb : b ∈ S) : X.Cl (at' ι S) (ι (place b)) :=
  Space.Cl.mem (mem_image_of_mem _ hb)

omit [Fintype L] [Fintype P] in
lemma at_cl {S : Finset (Base L P)} (hS : ∀ b ∈ S, X.Cl A (ι (place b))) :
    ∀ a ∈ at' ι S, X.Cl A a := by
  intro a ha
  obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
  exact hS b hb

include h

lemma row_out (i : Node) (hd : ∀ k, X.Cl A (ι (datum i k)))
    (hm : ∀ s, D.touches i s → X.Cl A (ι (mask s))) : X.Cl A (ι (out i)) := by
  apply h.want (.row i (out i) rfl) (by simp)
  rintro (⟨j,k⟩|s|j|_|_) ⟨hj,hn⟩
  · obtain rfl : i = j := hj
    exact hd k
  · exact hm s hj
  · obtain rfl : i = j := hj
    exact absurd rfl hn
  · exact hj.elim
  exact hj.elim

lemma row_mask (i : Node) (s : P) (hs : D.touches i s) (hd : ∀ k, X.Cl A (ι (datum i k)))
    (hm : ∀ t, D.touches i t → t ≠ s → X.Cl A (ι (mask t))) (ho : X.Cl A (ι (out i))) :
    X.Cl A (ι (mask s)) := by
  apply h.want (.row i (mask s) hs) (by simp)
  rintro (⟨j,k⟩|t|j|_|_) ⟨hj,hn⟩
  · obtain rfl : i = j := hj
    exact hd k
  · exact hm t hj fun e => hn (by simp [e])
  · obtain rfl : i = j := hj
    exact ho
  · exact hj.elim
  exact hj.elim

lemma row_datum (i : Node) (k : L) (hd : ∀ k', k' ≠ k → X.Cl A (ι (datum i k')))
    (hm : ∀ t, D.touches i t → X.Cl A (ι (mask t))) (ho : X.Cl A (ι (out i))) :
    X.Cl A (ι (datum i k)) := by
  apply h.want (.row i (datum i k) rfl) (by simp)
  rintro (⟨j,k'⟩|t|j|_|_) ⟨hj,hn⟩
  · obtain rfl : i = j := hj
    exact hd k' fun e => hn (by simp [e])
  · exact hm t hj
  · obtain rfl : i = j := hj
    exact ho
  · exact hj.elim
  exact hj.elim

lemma sum_out (hd : ∀ i k, X.Cl A (ι (datum i k))) : X.Cl A (ι sum) := by
  apply h.want (.check false sum rfl) (by simp)
  rintro (⟨j,k⟩|t|j|_|_) ⟨hj,hn⟩
  · exact hd j k
  · exact hj.elim
  · exact hj.elim
  · exact absurd rfl hn
  exact Bool.noConfusion hj

lemma weighted_out (hd : ∀ i k, X.Cl A (ι (datum i k))) : X.Cl A (ι weighted) := by
  apply h.want (.check true weighted rfl) (by simp)
  rintro (⟨j,k⟩|t|j|_|_) ⟨hj,hn⟩
  · exact hd j k
  · exact hj.elim
  · exact hj.elim
  · exact Bool.noConfusion hj
  exact absurd rfl hn

lemma sum_datum (i : Node) (k : L) (hd : ∀ j k', (j,k') ≠ (i,k) → X.Cl A (ι (datum j k')))
    (hs : X.Cl A (ι sum)) : X.Cl A (ι (datum i k)) := by
  apply h.want (.check false (datum i k) trivial) (by simp)
  rintro (⟨j,k'⟩|t|j|_|_) ⟨hj,hn⟩
  · refine hd j k' fun e => hn ?_
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    rfl
  · exact hj.elim
  · exact hj.elim
  · exact hs
  exact Bool.noConfusion hj

lemma spread (i : Node) (hd : ∀ j k, j ≠ i → X.Cl A (ι (datum j k)))
    (hm : ∀ t, X.Cl A (ι (mask t))) (hs : X.Cl A (ι sum)) : X.Cl A (ι (out i)) := by
  apply h.want (.spread i) (by exact id)
  rintro (⟨j,k⟩|t|j|_|_) hj
  · exact hd j k hj
  · exact hm t
  · exact hj.elim
  · exact hs
  exact hj.elim

lemma port (s : P) (hd : ∀ i k, (i,k) ≠ (D.a s,D.e) → (i,k) ≠ (D.b s,D.lab s) →
      X.Cl A (ι (datum i k))) (hm : ∀ t, t ≠ s → X.Cl A (ι (mask t)))
    (hw : X.Cl A (ι weighted)) (ho : X.Cl A (ι (out (D.b s)))) :
    X.Cl A (ι (out (D.a s))) := by
  apply h.want (.port s) (fun e => D.sides s e)
  rintro (⟨i,k⟩|t|j|_|_) hj
  · refine hd i k ?_ ?_
    · intro e
      obtain ⟨h1,h2⟩ := Prod.mk.inj e
      exact hj.1 h1 h2
    intro e
    obtain ⟨h1,h2⟩ := Prod.mk.inj e
    exact hj.2 h1 h2
  · exact hm t hj
  · obtain rfl : j = D.b s := hj
    exact ho
  · exact hj.elim
  exact hw

lemma square (q : Q) (hd : ∀ i k, X.Cl A (ι (datum i k)))
    (hm : ∀ s, s ≠ D.x q → s ≠ D.y q → s ≠ D.u q → s ≠ D.v q → X.Cl A (ι (mask s)))
    (ho : ∀ i, i ≠ 0 → X.Cl A (ι (out i))) : X.Cl A (ι (out 0)) := by
  apply h.want (.square q) (fun e => e rfl)
  rintro (⟨i,k⟩|t|j|_|_) hj
  · exact hd i k
  · exact hm t hj.1 hj.2.1 hj.2.2.1 hj.2.2.2
  · exact ho j hj
  · exact hj.elim
  exact hj.elim

lemma pair (hd : ∀ i k, X.Cl A (ι (datum i k)))
    (hm : ∀ s, s ≠ D.unitPort → s ≠ D.marked → X.Cl A (ι (mask s)))
    (h0 : X.Cl A (ι (out 0))) (h2 : X.Cl A (ι (out 2))) : X.Cl A (ι (mask D.marked)) := by
  apply h.want .pair (fun e => e.2 rfl)
  rintro (⟨i,k⟩|t|j|_|_) hj
  · exact hd i k
  · exact hm t hj.1 hj.2
  · rcases hj with rfl|rfl
    · exact h0
    exact h2
  · exact hj.elim
  exact hj.elim

/-! Ranks of independent positions. -/

lemma mu_le (S : Finset (Base L P)) : mu X ι S ≤ #S := by
  induction S using Finset.induction_on with
  | empty => simp [mu,at',X.empty]
  | @insert b S hb ih =>
    unfold mu at' at *
    rw [image_insert,card_insert_of_notMem hb]
    push_cast
    have h1 : X.F {(ι ∘ place) b} ≤ 1 := h.unit (place b)
    linarith [X.add_one ((ι ∘ place) b) (S.image (ι ∘ place))]

lemma all_data {S : Finset (Base L P)} (hS : S = univ) (m : Mark L P) : X.Cl (at' ι S) (ι m) := by
  subst hS
  have hd (i : Node) (k : L) : X.Cl (at' ι (univ : Finset (Base L P))) (ι (datum i k)) :=
    at_mem (b:=.inl (i,k)) (mem_univ _)
  have hm (s : P) : X.Cl (at' ι (univ : Finset (Base L P))) (ι (mask s)) :=
    at_mem (b:=.inr s) (mem_univ _)
  cases m with
  | datum i k => exact hd i k
  | mask s => exact hm s
  | out i => exact h.row_out i (hd i) fun s _ => hm s
  | sum => exact h.sum_out hd
  | weighted => exact h.weighted_out hd

omit h in
lemma card_mark : Fintype.card (Mark L P) = Fintype.card (Base L P) + 6 := by
  let e : Mark L P ≃ Base L P ⊕ (Node ⊕ Bool) :=
    ⟨fun | datum i k => .inl (.inl (i,k)) | mask s => .inl (.inr s) | out i => .inr (.inl i)
         | sum => .inr (.inr false) | weighted => .inr (.inr true),
      fun | .inl (.inl p) => datum p.1 p.2 | .inl (.inr s) => mask s | .inr (.inl i) => out i
          | .inr (.inr false) => sum | .inr (.inr true) => weighted,
      by rintro (_|_|_|_|_) <;> rfl,by rintro ((_|_)|(_|(_|_))) <;> rfl⟩
  rw [Fintype.card_congr e,Fintype.card_sum]
  simp

lemma mu_eq (S : Finset (Base L P)) : mu X ι S = #S := by
  apply le_antisymm (h.mu_le S)
  have h1 : X.F (univ.image ι) ≤ mu X ι univ := by
    apply Space.rank_le
    intro a ha
    obtain ⟨m,-,rfl⟩ := mem_image.mp ha
    exact h.all_data rfl m
  have h2 := h.total
  rw [card_mark] at h2
  push_cast at h2
  have h3 : mu X ι univ ≤ mu X ι S + mu X ι Sᶜ := by
    unfold mu at'
    rw [← union_compl S,image_union]
    exact X.join _ _
  have h4 := h.mu_le Sᶜ
  have h5 : (#S:ℝ) + #Sᶜ = Fintype.card (Base L P) := by exact_mod_cast card_add_card_compl S
  linarith

lemma mu_union {S T : Finset (Base L P)} (hd : Disjoint S T) :
    mu X ι (S ∪ T) = mu X ι S + mu X ι T := by
  rw [h.mu_eq,h.mu_eq,h.mu_eq,card_union_of_disjoint hd,Nat.cast_add]

lemma mu_erase {S : Finset (Base L P)} {b : Base L P} (hb : b ∈ S) :
    mu X ι (S.erase b) = mu X ι S - 1 := by
  rw [h.mu_eq,h.mu_eq,card_erase_of_mem hb,Nat.cast_sub (card_pos.mpr ⟨b,hb⟩),Nat.cast_one]

end Rules
end
end RateCut.Force
