import Programs.Seven
import Programs.Strict
import Programs.Printed

/-! Graphs whose unrestricted rate is known in advance, while no c.e. test recognizes that a linear
    rate attains it. Each is the disjoint union of an output of Theorem 2 and one fixed graph. -/

namespace RateCut.Optima
open Finset Function Module Frames3 Block Source Cert Cert.Published
open scoped Classical
noncomputable section

/-! The program that attaches a fixed graph. -/

def cell (a b : MatrixCode) (i j : ℕ) : Bool :=
  if i < a.1 then (if j < a.1 then Padding.arc a i j else false) else
    if j < a.1 then false else Padding.arc b (i-a.1) (j-a.1)

def attach (b a : MatrixCode) : MatrixCode :=
  (a.1+b.1,(List.range (a.1+b.1)).map fun i => (List.range (a.1+b.1)).map fun j => cell a b i j)

theorem attach_primitive (b : MatrixCode) : Primrec (attach b) := by
  open Primrec in
  have n : Primrec fun a : MatrixCode => a.1+b.1 := nat_add.comp fst (const _)
  have h : Primrec₂ fun (t : MatrixCode × ℕ) (j : ℕ) => cell t.1 b t.2 j := by
    have a : Primrec fun t : (MatrixCode × ℕ) × ℕ => t.1.1 := fst.comp fst
    have i : Primrec fun t : (MatrixCode × ℕ) × ℕ => t.1.2 := snd.comp fst
    have j : Primrec fun t : (MatrixCode × ℕ) × ℕ => t.2 := snd
    have m := fst.comp a
    exact Primrec.ite (nat_lt.comp i m)
      (Primrec.ite (nat_lt.comp j m) (Padding.arc_primitive a i j) (const false))
      (Primrec.ite (nat_lt.comp j m) (const false)
        (Padding.arc_primitive (const b) (nat_sub.comp i m) (nat_sub.comp j m)))
  have row : Primrec₂ fun (a : MatrixCode) (i : ℕ) =>
      (List.range (a.1+b.1)).map fun j => cell a b i j :=
    list_map (list_range.comp (n.comp fst)) h
  exact n.pair (list_map (list_range.comp n) row)

variable {G J : Graph} {n m : ℕ}

def both (e : G.D ≃ Fin n) (f : J.D ≃ Fin m) : (pair G J).D ≃ Fin (n+m) :=
  (Equiv.sumCongr e f).trans finSumFinEquiv

/-- The first message is demanded by a receiver that knows the second. -/
def Known {H : Graph} (x y : H.D) : Prop := x ≠ y ∧ y ∉ H.miss x

lemma known_left (x y : G.D) : Known (H:=pair G J) (.inl x) (.inl y) ↔ Known x y :=
  and_congr (not_congr Sum.inl_injective.eq_iff)
    (not_congr ⟨fun h => h y rfl,fun h _ e => Sum.inl_injective e ▸ h⟩)

lemma known_right (x y : J.D) : Known (H:=pair G J) (.inr x) (.inr y) ↔ Known x y :=
  and_congr (not_congr Sum.inr_injective.eq_iff)
    (not_congr ⟨fun h => h y rfl,fun h _ e => Sum.inr_injective e ▸ h⟩)

lemma known_cross (x : G.D) (y : J.D) :
    ¬ Known (H:=pair G J) (.inl x) (.inr y) ∧ ¬ Known (H:=pair G J) (.inr y) (.inl x) :=
  ⟨fun h => h.2 fun _ e => (Sum.inr_ne_inl e).elim,fun h => h.2 fun _ e => (Sum.inl_ne_inr e).elim⟩

theorem attach_ok (e : G.D ≃ Fin n) (f : J.D ≃ Fin m) :
    attach (ordinary J f) (ordinary G e) = ordinary (pair G J) (both e f) := by
  have listed {β : Type} (g : ℕ → β) :
      (List.range (n+m)).map g = List.ofFn (fun j : Fin (n+m) => g j.val) := by
    apply List.ext_getElem (by simp)
    intro k h hk
    simp
  refine Prod.ext rfl ?_
  change ((List.range (n+m)).map fun i => (List.range (n+m)).map fun j =>
    cell (ordinary G e) (ordinary J f) i j) = _
  rw [listed]
  apply congrArg List.ofFn
  funext i
  rw [listed]
  apply congrArg List.ofFn
  funext j
  have left (i : Fin n) : (both e f).symm (Fin.castAdd m i) = .inl (e.symm i) := by
    apply (Equiv.symm_apply_eq _).mpr
    change _ = finSumFinEquiv (Sum.inl (e (e.symm i)))
    rw [e.apply_symm_apply,finSumFinEquiv_apply_left]
  have right (i : Fin m) : (both e f).symm (Fin.natAdd n i) = .inr (f.symm i) := by
    apply (Equiv.symm_apply_eq _).mpr
    change _ = finSumFinEquiv (Sum.inr (f (f.symm i)))
    rw [f.apply_symm_apply,finSumFinEquiv_apply_right]
  have hn : (ordinary G e).1 = n := rfl
  have ga (i j : Fin n) := Padding.read_arc (G:=dual G) e i j
  have ja (i j : Fin m) := Padding.read_arc (G:=dual J) f i j
  change _ = decide (Known ((both e f).symm i) ((both e f).symm j))
  unfold cell
  rw [hn]
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · rw [ite_eq_left (by simp),ite_eq_left (by simp),left,left]
    exact (ga i j).trans (decide_eq_decide.mpr (known_left (J:=J) (e.symm i) (e.symm j)).symm)
  · rw [ite_eq_left (by simp),ite_eq_right (by simp),left,right]
    exact (decide_eq_false (known_cross _ _).1).symm
  · rw [ite_eq_right (by simp),ite_eq_left (by simp),left,right]
    exact (decide_eq_false (known_cross _ _).2).symm
  rw [ite_eq_right (by simp),ite_eq_right (by simp),right,right]
  simp only [Fin.val_natAdd,Nat.add_sub_cancel_left]
  exact (ja i j).trans (decide_eq_decide.mpr (known_right (G:=G) (f.symm i) (f.symm j)).symm)

/-! Moving a linear rate through the disjoint union. -/

lemma within_sends {K : Type} [Field K] {r : ℝ} : Fields.Within G K r ↔
    ∃ a d : ℕ, 0 < d ∧ (a:ℝ) ≤ r*d ∧ Sends G K a d := by
  constructor
  · rintro ⟨N,I,_,_,_,hI,hr,⟨E⟩⟩
    exact ⟨_,_,hI,hr,Sends.fit E⟩
  rintro ⟨a,d,hd,hr,F,hF⟩
  obtain ⟨E⟩ := factorization hF
  exact ⟨_,_,inferInstance,inferInstance,inferInstance,by simpa using hd,by simpa using hr,⟨E⟩⟩

lemma within_up {K : Type} [Field K] {c b : ℕ} (hb : 0 < b) (hJ : Sends J K (c*b) b) {r : ℝ}
    (h : Fields.Within G K r) : Fields.Within (pair G J) K (r+c) := by
  obtain ⟨a,d,hd,hr,s⟩ := within_sends.mp h
  have hJ' := hJ.scale d
  rw [mul_comm d b] at hJ'
  refine within_sends.mpr ⟨_,b*d,by positivity,?_,(s.scale b).join hJ'⟩
  have := mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (α:=ℝ) b)
  push_cast
  linarith

lemma within_down {K : Type} [Field K] {c : ℕ} (hJ : ∀ a d : ℕ, Sends J K a d → c*d ≤ a) {r : ℝ}
    (h : Fields.Within (pair G J) K (r+c)) : Fields.Within G K r := by
  obtain ⟨a,d,hd,hr,s⟩ := within_sends.mp h
  obtain ⟨x,y,hx,hy,rfl⟩ := s.split
  have h1 : (c:ℝ)*d ≤ y := by exact_mod_cast hJ y d hy
  refine within_sends.mpr ⟨x,d,hd,?_,hx⟩
  push_cast at hr
  linarith

/-- Attaching one fixed graph adds 16 to the rate over each field, and to the infimum over all
    fields. -/
lemma exists_partner : ∃ J : Graph, J.atMost 14 ∧ ∀ B, Strict.Linear B →
    ∀ G : Graph, (G.AllLinear 3 → B (pair G J) (19:ℕ)) ∧ (B (pair G J) (19:ℕ) → B G 3) := by
  obtain ⟨J,up,low,free⟩ := exists_gap
  have cast (ε : ℝ) : ((19:ℕ):ℝ)+ε = 3+ε+(16:ℕ) := by
    push_cast
    ring
  refine ⟨J,free,fun B hB G => ?_⟩
  rcases hB with rfl|⟨K,_,rfl⟩
  · refine ⟨fun h ε he => ⟨ZMod 2,inferInstance,?_⟩,fun h ε he => ?_⟩
    · obtain ⟨b,hb,s⟩ := up (ZMod 2)
      rw [cast]
      exact within_up hb s (h (ZMod 2) ε he)
    obtain ⟨K,_,h⟩ := h ε he
    rw [cast] at h
    exact ⟨K,inferInstance,within_down (low K) h⟩
  refine ⟨fun h ε he => ?_,fun h ε he => ?_⟩
  · obtain ⟨b,hb,s⟩ := up K
    rw [cast]
    exact within_up hb s (h K ε he)
  have h := h ε he
  rw [cast] at h
  exact within_down (low K) h

lemma linear_free {B : Graph → ℝ → Prop} (hB : Strict.Linear B) {r : ℝ} (h : B G r) :
    G.atMost r := by
  rcases hB with rfl|⟨K,_,rfl⟩
  · exact Fields.any_broadcast h
  exact Fields.lower h

/-- Even among graphs of unrestricted rate at most 19, attaining 19 by linear codes has no c.e.
    test. -/
theorem no_test (group : Force.GroupTheorem) {B : Graph → ℝ → Prop} (hB : Strict.Linear B) :
    ¬ ∃ p : MatrixCode → Prop, REPred p ∧
      ∀ (G : Graph) (n : ℕ) (e : G.D ≃ Fin n), G.atMost (19:ℕ) →
        (p (ordinary G e) ↔ B G (19:ℕ)) := by
  obtain ⟨J,free,partner⟩ := exists_partner
  rintro ⟨p,hp,test⟩
  obtain ⟨F,hF,build⟩ := Full.change_of_threshold (q:=3) (by norm_num)
  let f := Fintype.equivFin J.D
  let code (a : MatrixCode) : MatrixCode := attach (ordinary J f) (F ((6,1),1,a)).1
  have hcode : Primrec code := (attach_primitive _).comp
    (Prim.first (hF.comp ((Primrec.const _).pair ((Primrec.const _).pair Primrec.id))))
  apply Force.inseparable group.hard
  refine ⟨fun a => p (code a),Semi.pull hp hcode.to_comp,?_⟩
  intro G n e
  obtain ⟨H,S,⟨k,g,hk⟩,-,out⟩ := build G n e 6 1 (by norm_num) one_pos
  obtain ⟨-,-,-,up,yes,no⟩ := Separate.linear_of_outcome out false
  push_cast at up yes no
  have hk' : code (ordinary G e) = ordinary (pair H J) (both g f) :=
    (congrArg (attach _) hk).trans (attach_ok (G:=H) g f)
  have small : (pair H J).atMost (19:ℕ) := by
    intro ε he
    obtain ⟨Q,C,fq,fc,E,hq,hE,hr⟩ := atMost_pair (Fields.lower (up ℚ)) free ε he
    refine ⟨Q,C,fq,fc,E,hq,hE,hr.trans ?_⟩
    push_cast
    linarith
  dsimp only
  rw [hk',test _ _ _ small]
  exact ⟨fun h => (partner B hB H).1 (yes h),
    fun h hn => h (no (linear_free hB ((partner B hB H).2 hn)))⟩

end
end RateCut.Optima
