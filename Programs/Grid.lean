import Programs.Listed
import Programs.Published
import Programs.Solid

/-! A primitive recursive check of a fit with integer entries. An entry is a difference of two
    natural numbers, and the entries of all blocks are stored in one list. -/

namespace RateCut.Cert.Grid
open Published
open scoped Classical

abbrev Entries := List (ℕ × ℕ)

def spot (l k i s t : ℕ) : ℕ := (i*l+s)*k+t
def entry (T : Entries) (l k i s t : ℕ) : ℕ × ℕ := T.getD (spot l k i s t) (0,0)

def plus (l k : ℕ) (C R : Entries) (i j t t' : ℕ) : ℕ :=
  ((List.range l).map fun s => (entry R l k i s t).1*(entry C l k j s t').1 +
    (entry R l k i s t).2*(entry C l k j s t').2).sum

def minus (l k : ℕ) (C R : Entries) (i j t t' : ℕ) : ℕ :=
  ((List.range l).map fun s => (entry R l k i s t).1*(entry C l k j s t').2 +
    (entry R l k i s t).2*(entry C l k j s t').1).sum

/-- The diagonal blocks are the scalar c and the missing blocks vanish, modulo p. -/
def Checks (a : MatrixCode) (p c l k : ℕ) (C R : Entries) : Prop :=
  ∀ i ∈ List.range a.1, ∀ j ∈ List.range a.1, ∀ t ∈ List.range k, ∀ t' ∈ List.range k,
    (i = j → plus l k C R i j t t' % p =
      (minus l k C R i j t t' + if t = t' then c else 0) % p) ∧
    (¬ i = j → ¬ Padding.arc a i j = true →
      plus l k C R i j t t' % p = minus l k C R i j t t' % p)

section
variable {α : Type} [Primcodable α]

theorem pentry {T : α → Entries} {l k i s t : α → ℕ} (hT : Primrec T) (hl : Primrec l)
    (hk : Primrec k) (hi : Primrec i) (hs : Primrec s) (ht : Primrec t) :
    Primrec fun a => entry (T a) (l a) (k a) (i a) (s a) (t a) := by
  exact Prim.getD hT (Prim.add (Prim.mul (Prim.add (Prim.mul hi hl) hs) hk) ht)

theorem pplus {C R : α → Entries} {l k i j t t' : α → ℕ} (hC : Primrec C) (hR : Primrec R)
    (hl : Primrec l) (hk : Primrec k) (hi : Primrec i) (hj : Primrec j) (ht : Primrec t)
    (ht' : Primrec t') :
    Primrec fun a => plus (l a) (k a) (C a) (R a) (i a) (j a) (t a) (t' a) := by
  have up {f : α → ℕ} (hf : Primrec f) : Primrec fun x : α × ℕ => f x.1 := hf.comp Primrec.fst
  have h1 := pentry (hR.comp (Primrec.fst (β:=ℕ))) (up hl) (up hk) (up hi) Primrec.snd (up ht)
  have h2 := pentry (hC.comp (Primrec.fst (β:=ℕ))) (up hl) (up hk) (up hj) Primrec.snd (up ht')
  exact Prim.sum (Prim.map (Prim.range hl) (Prim.add
    (Prim.mul (Prim.first h1) (Prim.first h2)) (Prim.mul (Prim.second h1) (Prim.second h2))))

theorem pminus {C R : α → Entries} {l k i j t t' : α → ℕ} (hC : Primrec C) (hR : Primrec R)
    (hl : Primrec l) (hk : Primrec k) (hi : Primrec i) (hj : Primrec j) (ht : Primrec t)
    (ht' : Primrec t') :
    Primrec fun a => minus (l a) (k a) (C a) (R a) (i a) (j a) (t a) (t' a) := by
  have up {f : α → ℕ} (hf : Primrec f) : Primrec fun x : α × ℕ => f x.1 := hf.comp Primrec.fst
  have h1 := pentry (hR.comp (Primrec.fst (β:=ℕ))) (up hl) (up hk) (up hi) Primrec.snd (up ht)
  have h2 := pentry (hC.comp (Primrec.fst (β:=ℕ))) (up hl) (up hk) (up hj) Primrec.snd (up ht')
  exact Prim.sum (Prim.map (Prim.range hl) (Prim.add
    (Prim.mul (Prim.first h1) (Prim.second h2)) (Prim.mul (Prim.second h1) (Prim.first h2))))

theorem primitive {a : α → MatrixCode} {p c l k : α → ℕ} {C R : α → Entries} (ha : Primrec a)
    (hp : Primrec p) (hc : Primrec c) (hl : Primrec l) (hk : Primrec k) (hC : Primrec C)
    (hR : Primrec R) : PrimrecPred fun x => Checks (a x) (p x) (c x) (l x) (k x) (C x) (R x) := by
  have up {β : Type} [Primcodable β] {f : α → β} (hf : Primrec f) :
      Primrec fun x : (((α × ℕ) × ℕ) × ℕ) × ℕ => f x.1.1.1.1 :=
    hf.comp (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
  have hi : Primrec fun x : (((α × ℕ) × ℕ) × ℕ) × ℕ => x.1.1.1.2 := by prim
  have hj : Primrec fun x : (((α × ℕ) × ℕ) × ℕ) × ℕ => x.1.1.2 := by prim
  have ht : Primrec fun x : (((α × ℕ) × ℕ) × ℕ) × ℕ => x.1.2 := by prim
  have ht' : Primrec fun x : (((α × ℕ) × ℕ) × ℕ) × ℕ => x.2 := by prim
  have h1 := pplus (up hC) (up hR) (up hl) (up hk) hi hj ht ht'
  have h2 := pminus (up hC) (up hR) (up hl) (up hk) hi hj ht ht'
  have h3 := up hp
  have h4 := up hc
  have h5 := Prim.arc (up ha) hi hj
  have body : PrimrecPred fun x : (((α × ℕ) × ℕ) × ℕ) × ℕ =>
      (x.1.1.1.2 = x.1.1.2 →
        plus (l x.1.1.1.1) (k x.1.1.1.1) (C x.1.1.1.1) (R x.1.1.1.1) x.1.1.1.2 x.1.1.2 x.1.2 x.2
          % p x.1.1.1.1 =
        (minus (l x.1.1.1.1) (k x.1.1.1.1) (C x.1.1.1.1) (R x.1.1.1.1) x.1.1.1.2 x.1.1.2 x.1.2 x.2
          + if x.1.2 = x.2 then c x.1.1.1.1 else 0) % p x.1.1.1.1) ∧
      (¬ x.1.1.1.2 = x.1.1.2 → ¬ Padding.arc (a x.1.1.1.1) x.1.1.1.2 x.1.1.2 = true →
        plus (l x.1.1.1.1) (k x.1.1.1.1) (C x.1.1.1.1) (R x.1.1.1.1) x.1.1.1.2 x.1.1.2 x.1.2 x.2
          % p x.1.1.1.1 =
        minus (l x.1.1.1.1) (k x.1.1.1.1) (C x.1.1.1.1) (R x.1.1.1.1) x.1.1.1.2 x.1.1.2 x.1.2 x.2
          % p x.1.1.1.1) :=
    Prim.conj (Prim.imp (Prim.eq hi hj) (Prim.eq (Prim.mod h1 h3) (Prim.mod (Prim.add h2
      (Prim.ite (Prim.eq ht ht') h4 (Primrec.const 0))) h3)))
      (Prim.imp (Prim.neg (Prim.eq hi hj)) (Prim.imp (Prim.neg (Prim.eq h5 (Primrec.const true)))
        (Prim.eq (Prim.mod h1 h3) (Prim.mod h2 h3))))
  exact Prim.all (Prim.range (Prim.first ha)) (Prim.all (Prim.range (Prim.first (ha.comp Primrec.fst)))
    (Prim.all (Prim.range (hk.comp (Primrec.fst.comp Primrec.fst)))
      (Prim.all (Prim.range (hk.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))) body)))
end

noncomputable section

def value (p : ℕ) (z : ℕ × ℕ) : ZMod p := (z.1 : ZMod p) - (z.2 : ZMod p)

lemma value_onto (p : ℕ) (x : ZMod p) : ∃ z, value p z = x := by
  obtain ⟨n,rfl⟩ := ZMod.intCast_surjective x
  refine ⟨(n.toNat,(-n).toNat),?_⟩
  have h : (n.toNat:ℤ) - ((-n).toNat:ℤ) = n := by omega
  rw [value]
  exact_mod_cast congrArg (Int.cast (R:=ZMod p)) h

lemma list_sum {M : Type} [AddCommMonoid M] (f : ℕ → M) (l : ℕ) :
    ((List.range l).map f).sum = ∑ s : Fin l, f s := by
  rw [Fin.sum_univ_eq_sum_range f l]
  induction l with
  | zero => rfl
  | succ l ih => rw [List.range_succ,List.map_append,List.sum_append,ih,Finset.sum_range_succ]; simp

lemma product (p l k : ℕ) (C R : Entries) (i j t t' : ℕ) :
    (plus l k C R i j t t' : ZMod p) - (minus l k C R i j t t' : ZMod p) =
      ∑ s : Fin l, value p (entry R l k i s t) * value p (entry C l k j s t') := by
  rw [plus,minus,list_sum,list_sum,Nat.cast_sum,Nat.cast_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro s _
  simp only [value]
  push_cast
  ring

lemma tabulate {β : Type} (f : ℕ → ℕ → ℕ → β) (n l k : ℕ) (d : β) :
    ∃ T : List β, ∀ i < n, ∀ s < l, ∀ t < k, T.getD (spot l k i s t) d = f i s t := by
  refine ⟨(List.range (n*l*k)).map fun z => f (z/k/l) (z/k%l) (z%k),?_⟩
  intro i hi s hs t ht
  have h1 : i*l+s < n*l := by nlinarith
  have hz : spot l k i s t < n*l*k := by
    unfold spot
    nlinarith
  have hk : 0 < k := by omega
  have hl : 0 < l := by omega
  have e1 : spot l k i s t / k = i*l+s := by
    rw [spot,Nat.add_comm,Nat.add_mul_div_right _ _ hk,Nat.div_eq_of_lt ht,Nat.zero_add]
  have e2 : spot l k i s t % k = t := by
    rw [spot,Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt ht]
  have e3 : (i*l+s)/l = i := by
    rw [Nat.add_comm,Nat.add_mul_div_right _ _ hl,Nat.div_eq_of_lt hs,Nat.zero_add]
  have e4 : (i*l+s)%l = s := by
    rw [Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hs]
  rw [List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range hz]
  simp only [Option.map_some,Option.getD_some,e1,e2,e3,e4]

variable {G : Graph} {n p c l k : ℕ}

lemma ordinary_arc (e : G.D ≃ Fin n) (i j : G.D) :
    Padding.arc (ordinary G e) (e i).val (e j).val = true ↔ i ≠ j ∧ j ∉ G.miss i := by
  have h := Padding.read_arc (G:=dual G) e (e i) (e j)
  rw [show Padding.arc (ordinary G e) (e i).val (e j).val = _ from h,decide_eq_true_eq]
  change (e.symm (e i) ≠ e.symm (e j) ∧ e.symm (e j) ∉ G.miss (e.symm (e i))) ↔ _
  rw [e.symm_apply_apply,e.symm_apply_apply]

lemma missing_arc (e : G.D ≃ Fin n) (i j : G.D) :
    (¬ (e i).val = (e j).val ∧ ¬ Padding.arc (ordinary G e) (e i).val (e j).val = true) ↔
      j ∈ G.miss i := by
  rw [ordinary_arc,Fin.val_inj,e.injective.eq_iff]
  constructor
  · rintro ⟨h1,h2⟩
    by_contra hn
    exact h2 ⟨h1,hn⟩
  exact fun hj => ⟨fun he => G.loop i (he ▸ hj),fun hn => hn.2 hj⟩

theorem correct (e : G.D ≃ Fin n) :
    (∃ C R, Checks (ordinary G e) p c l k C R) ↔ Solid.Fit G p c l k := by
  have eqm (x y : ℕ) : x % p = y % p ↔ (x : ZMod p) = (y : ZMod p) :=
    (ZMod.natCast_eq_natCast_iff' x y p).symm
  constructor
  · rintro ⟨C,R,h⟩
    let C' (i : G.D) : Matrix (Fin l) (Fin k) (ZMod p) := fun s t => value p (entry C l k (e i) s t)
    let R' (i : G.D) : Matrix (Fin k) (Fin l) (ZMod p) := fun t s => value p (entry R l k (e i) s t)
    have hm (i j : G.D) (t t' : Fin k) : (R' i * C' j) t t' =
        (plus l k C R (e i) (e j) t t' : ZMod p) - (minus l k C R (e i) (e j) t t' : ZMod p) :=
      (Matrix.mul_apply ..).trans (product p l k C R (e i) (e j) t t').symm
    have hh (i j : G.D) (t t' : Fin k) := h _ (List.mem_range.mpr (e i).isLt) _
      (List.mem_range.mpr (e j).isLt) _ (List.mem_range.mpr t.isLt) _ (List.mem_range.mpr t'.isLt)
    refine ⟨C',R',?_,?_⟩
    · intro i
      ext t t'
      have h1 := (eqm _ _).mp ((hh i i t t').1 rfl)
      rw [hm,h1]
      by_cases ht : t = t'
      · simp [ht]
      simp [ht,Fin.val_inj]
    intro i j hj
    ext t t'
    obtain ⟨n1,n2⟩ := (missing_arc e i j).mpr hj
    rw [hm,(eqm _ _).mp ((hh i j t t').2 n1 n2),sub_self]
    rfl
  rintro ⟨C',R',h1,h0⟩
  choose rep hrep using value_onto p
  let fC (i s t : ℕ) : ℕ × ℕ := if h : i < n ∧ s < l ∧ t < k then
    rep (C' (e.symm ⟨i,h.1⟩) ⟨s,h.2.1⟩ ⟨t,h.2.2⟩) else (0,0)
  let fR (i s t : ℕ) : ℕ × ℕ := if h : i < n ∧ s < l ∧ t < k then
    rep (R' (e.symm ⟨i,h.1⟩) ⟨t,h.2.2⟩ ⟨s,h.2.1⟩) else (0,0)
  obtain ⟨C,hC⟩ := tabulate fC n l k (0,0)
  obtain ⟨R,hR⟩ := tabulate fR n l k (0,0)
  have vC (i : G.D) (s : Fin l) (t : Fin k) : value p (entry C l k (e i) s t) = C' i s t := by
    rw [entry,hC _ (e i).isLt _ s.isLt _ t.isLt]
    simp only [fC]
    rw [dite_eq_left ⟨(e i).isLt,s.isLt,t.isLt⟩,hrep]
    simp
  have vR (i : G.D) (s : Fin l) (t : Fin k) : value p (entry R l k (e i) s t) = R' i t s := by
    rw [entry,hR _ (e i).isLt _ s.isLt _ t.isLt]
    simp only [fR]
    rw [dite_eq_left ⟨(e i).isLt,s.isLt,t.isLt⟩,hrep]
    simp
  have hm (i j : G.D) (t t' : Fin k) :
      (plus l k C R (e i) (e j) t t' : ZMod p) - (minus l k C R (e i) (e j) t t' : ZMod p) =
        (R' i * C' j) t t' := by
    rw [product,Matrix.mul_apply]
    exact Finset.sum_congr rfl fun s _ => by rw [vR,vC]
  refine ⟨C,R,?_⟩
  intro i hi j hj t ht t' ht'
  obtain ⟨i,rfl⟩ : ∃ x : G.D, (e x).val = i := ⟨e.symm ⟨i,List.mem_range.mp hi⟩,by simp⟩
  obtain ⟨j,rfl⟩ : ∃ x : G.D, (e x).val = j := ⟨e.symm ⟨j,List.mem_range.mp hj⟩,by simp⟩
  obtain ⟨t,rfl⟩ : ∃ x : Fin k, x.val = t := ⟨⟨t,List.mem_range.mp ht⟩,rfl⟩
  obtain ⟨t',rfl⟩ : ∃ x : Fin k, x.val = t' := ⟨⟨t',List.mem_range.mp ht'⟩,rfl⟩
  constructor
  · intro he
    obtain rfl := e.injective (Fin.val_injective he)
    apply (eqm _ _).mpr
    have h := hm i i t t'
    rw [h1] at h
    rw [Nat.cast_add,← sub_eq_iff_eq_add',h]
    by_cases ht : t = t'
    · simp [ht]
    simp [ht,Fin.val_inj]
  intro n1 n2
  apply (eqm _ _).mpr
  have h := hm i j t t'
  rw [h0 i j ((missing_arc e i j).mp ⟨n1,n2⟩)] at h
  exact sub_eq_zero.mp h

end
end RateCut.Cert.Grid
