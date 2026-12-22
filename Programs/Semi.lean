import Programs.Prim

/-! Computably enumerable predicates by finite witnesses, their stages, and total selection. -/

namespace RateCut.Cert.Semi
open Encodable (decode)
open scoped Classical

variable {α β σ : Type} [Primcodable α] [Primcodable β] [Primcodable σ]

theorem both {p q : α → Prop} (hp : REPred p) (hq : REPred q) :
    REPred fun a => p a ∧ q a := by
  unfold REPred at hp hq
  have hg : Partrec₂ fun (a : α) (_ : Unit) => Part.assert (q a) fun _ => Part.some () :=
    hq.comp Computable.fst
  apply (hp.bind hg).dom_re.of_eq
  intro a
  simp [Part.dom_iff_mem,Part.mem_bind_iff,Part.mem_assert_iff]

theorem pull {p : β → Prop} (hp : REPred p) {f : α → β} (hf : Computable f) :
    REPred fun a => p (f a) := by
  unfold REPred at hp ⊢
  exact hp.comp hf

/-- A bounded computation decides each stage of a c.e. predicate. -/
theorem stages {Q : α → Prop} (h : REPred Q) :
    ∃ R : α → ℕ → Bool, Computable₂ R ∧ ∀ a, Q a ↔ ∃ t, R a t = true := by
  obtain ⟨c,hc⟩ := Nat.Partrec.Code.exists_code.mp h
  refine ⟨fun a t => (Nat.Partrec.Code.evaln t c (Encodable.encode a)).isSome,?_,?_⟩
  · have hp : Primrec fun x : α × ℕ => Nat.Partrec.Code.evaln x.2 c (Encodable.encode x.1) :=
      Nat.Partrec.Code.primrec_evaln.comp
        ((Primrec.snd.pair (Primrec.const c)).pair (Primrec.encode.comp Primrec.fst))
    exact (Primrec.option_isSome.comp hp).to_comp
  intro a
  have hd : Q a ↔ ∃ x, x ∈ c.eval (Encodable.encode a) := by
    rw [hc]
    simp [Part.mem_assert_iff]
  rw [hd]
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨t,ht⟩ := Nat.Partrec.Code.evaln_complete.mp hx
    exact ⟨t,Option.isSome_iff_exists.mpr ⟨x,ht⟩⟩
  rintro ⟨t,ht⟩
  obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp ht
  exact ⟨x,Nat.Partrec.Code.evaln_complete.mpr ⟨t,hx⟩⟩

theorem search {R : α → ℕ → Bool} (h : Computable₂ R) :
    REPred fun a => ∃ t, R a t = true := by
  have hp : Partrec₂ (fun a t => Part.some (R a t)) := h
  apply (Partrec.rfind hp).dom_re.of_eq
  intro a
  refine (Nat.rfind_dom (p:=fun k => Part.some (R a k))).trans ?_
  constructor
  · rintro ⟨k,hk,_⟩
    exact ⟨k,(Part.mem_some_iff.mp hk).symm⟩
  exact fun ⟨k,hk⟩ => ⟨k,Part.mem_some_iff.mpr hk.symm,fun _ => trivial⟩

theorem either {p q : α → Prop} (hp : PrimrecPred p) (hq : REPred q) :
    REPred fun a => p a ∨ q a := by
  obtain ⟨R,hR,h⟩ := stages hq
  have hz : Computable₂ fun (a : α) (_ : ℕ) => decide (p a) :=
    (hp.decide.comp Primrec.fst).to_comp
  have hor : Computable₂ fun (a : α) (s : ℕ) => decide (p a) || R a s :=
    Primrec.or.to_comp.comp hz hR
  refine REPred.of_eq (search hor) (fun a => ?_)
  rw [h a]
  simp only [Bool.or_eq_true,decide_eq_true_eq,exists_or,exists_const]

/-- Existence of a finite witness subject to a primitive recursive check. -/
theorem witness {Q : α → σ → Prop} (h : PrimrecPred fun t : α × σ => Q t.1 t.2) :
    REPred fun a => ∃ s, Q a s := by
  let R (a : α) (t : ℕ) : Bool := ((decode t : Option σ).map fun s => decide (Q a s)).getD false
  have hR : Primrec₂ R := by
    have h1 : Primrec fun x : α × ℕ => (decode x.2 : Option σ) := Primrec.decode.comp Primrec.snd
    have h2 : Primrec₂ fun (x : α × ℕ) (s : σ) => decide (Q x.1 s) :=
      h.decide.comp ((Primrec.fst.comp Primrec.fst).pair Primrec.snd)
    exact Primrec.option_getD.comp (Primrec.option_map h1 h2) (Primrec.const false)
  apply (search hR.to_comp).of_eq
  intro a
  constructor
  · rintro ⟨t,ht⟩
    cases hs : (decode t : Option σ) with
    | none => simp [R,hs] at ht
    | some s => exact ⟨s,by simpa [R,hs] using ht⟩
  rintro ⟨s,hs⟩
  exact ⟨Encodable.encode s,by simp [R,hs]⟩

/-- A total relation that is c.e. has a computable selector. -/
theorem select {Q : α → ℕ → Prop} (h : REPred fun t : α × ℕ => Q t.1 t.2)
    (total : ∀ a, ∃ m, Q a m) : ∃ f : α → ℕ, Computable f ∧ ∀ a, Q a (f a) := by
  obtain ⟨R,hR,hq⟩ := stages h
  let g (a : α) (z : ℕ) : Option ℕ :=
    bif R (a,z.unpair.1) z.unpair.2 then some z.unpair.1 else none
  have hg : Computable₂ g := by
    have hz : Computable fun x : α × ℕ => x.2.unpair := Computable.unpair.comp Computable.snd
    exact Computable.cond (hR.comp (Computable.fst.pair (Computable.fst.comp hz))
      (Computable.snd.comp hz)) (Computable.option_some.comp (Computable.fst.comp hz))
      (Computable.const none)
  have hs := Partrec.rfindOpt hg
  have dom (a) : (Nat.rfindOpt (g a)).Dom := by
    obtain ⟨m,hm⟩ := total a
    obtain ⟨t,ht⟩ := (hq (a,m)).mp hm
    exact Nat.rfindOpt_dom.mpr ⟨Nat.pair m t,m,by simp [g,ht]⟩
  refine ⟨fun a => (Nat.rfindOpt (g a)).get (dom a),?_,?_⟩
  · exact hs.of_eq fun a => (Part.some_get (dom a)).symm
  intro a
  dsimp only
  generalize hm : (Nat.rfindOpt (g a)).get (dom a) = m
  obtain ⟨z,hz⟩ := Nat.rfindOpt_spec (hm ▸ Part.get_mem (dom a))
  cases hr : R (a,z.unpair.1) z.unpair.2 with
  | false => simp [g,hr] at hz
  | true =>
    have he : z.unpair.1 = m := by simpa [g,hr] using hz
    exact he ▸ (hq (a,z.unpair.1)).mpr ⟨_,hr⟩

end RateCut.Cert.Semi
