import LP.Codes

/-! Bounded quantification over a primitive recursive finite list. -/
namespace RateCut.Cert
open Primrec
open scoped Classical

variable {α β : Type} [Primcodable α] [Primcodable β]

lemma universal {f : α → List β} {p : α → β → Prop}
    (hf : Primrec f) (hp : PrimrecRel p) : PrimrecPred (fun x => ∀ j ∈ f x, p x j) := by
  let step (a : α) (t : β × Bool) := decide (p a t.1) && t.2
  have hs : Primrec₂ step := Primrec.and.comp
    (hp.decide.comp fst (fst.comp snd)) (snd.comp snd)
  have h := list_foldr hf (const true) hs
  apply (Primrec.eq.comp h (const true)).of_eq
  intro a
  generalize f a = l
  induction l with
  | nil => simp
  | cons j l ih => simp only [List.foldr_cons,step,Bool.and_eq_true,decide_eq_true_eq,List.forall_mem_cons]; exact and_congr_right (fun _ => ih)

lemma some_entry {f : α → List β} {p : α → β → Prop}
    (hf : Primrec f) (hp : PrimrecRel p) : PrimrecPred (fun x => ∃ j ∈ f x, p x j) := by
  have hn : PrimrecRel (fun a j => ¬ p a j) := PrimrecPred.not hp
  exact (universal hf hn).not.of_eq (by intro; simp)

lemma implies {p q : α → Prop} (hp : PrimrecPred p) (hq : PrimrecPred q) :
    PrimrecPred (fun a => p a → q a) :=
  (hp.not.or hq).of_eq (by intro; exact or_iff_not_imp_left.trans (by simp))

lemma equivalent {p q : α → Prop} (hp : PrimrecPred p) (hq : PrimrecPred q) :
    PrimrecPred (fun a => p a ↔ q a) :=
  ((implies hp hq).and (implies hq hp)).of_eq (by intro; exact iff_iff_implies_and_implies.symm)

lemma on_codes {p : MatrixCode → Prop} (hp : PrimrecPred p) :
    ComputablePred (fun i => p (read i)) := by
  obtain ⟨d,h⟩ := hp
  exact ⟨fun i => d (read i), (h.comp read_primitive).to_comp⟩

end RateCut.Cert
