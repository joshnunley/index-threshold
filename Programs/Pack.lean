import Programs.Tag

namespace RateCut.Cert.Fold
open Half Primrec
open scoped Classical
noncomputable section
abbrev Entry := Tag × Bits

def chooseRow (k : ℕ) (x : Tag) (z : Entry) : List (ℕ × Bits) :=
  if x = z.1 then [(k,z.2)] else []

variable {α : Type} [Primcodable α]
lemma pchoose {k : α → ℕ} {x : α → Tag} {z : α → Entry} (hk : Primrec k) (hx : Primrec x)
    (hz : Primrec z) : Primrec (fun a => chooseRow (k a) (x a) (z a)) :=
  Primrec.ite (Primrec.eq.comp hx (fst.comp hz)) (singleton (hk.pair (snd.comp hz))) (const [])

def gather (l : List Tag) (r : List Entry) (k : ℕ) :=
  r.flatMap (chooseRow k (l.getD k (0,0)))

def pack (l : List Tag) (r : List Entry) : Bundle.Spec :=
  (l.length,(List.range l.length).flatMap (gather l r))

lemma ppack : Primrec₂ pack := by
  have pg : Primrec₂ (fun t : List Tag × List Entry => fun k => gather t.1 t.2 k) :=
    list_flatMap (snd.comp fst) (show Primrec₂
      (fun t : (List Tag × List Entry) × ℕ => fun z => chooseRow t.2
        (t.1.1.getD t.2 (0,0)) z) from pchoose (snd.comp fst)
          ((list_getD (0,0)).comp (fst.comp (fst.comp fst)) (snd.comp fst)) snd)
  exact (list_length.comp fst).pair (list_flatMap (list_range.comp (list_length.comp fst)) pg)

lemma mem_pack {l : List Tag} {r : List Entry} (i : Fin l.length) (b : Bits) :
    (i.val,b) ∈ (pack l r).2 ↔ (l.get i,b) ∈ r := by
  simp only [pack,List.mem_flatMap,List.mem_range,gather]
  have hv : l.getD i.val (0,0) = l.get i := by simp
  constructor
  · rintro ⟨k,_,⟨x,v⟩,hr,h⟩
    unfold chooseRow at h
    split at h
    · rename_i hx
      simp only [List.mem_singleton,Prod.mk.injEq] at h
      obtain ⟨rfl,rfl⟩ := h
      rw [← hv,hx]
      exact hr
    contradiction
  intro h
  exact ⟨_,i.isLt,_,h,by simp [chooseRow]⟩

variable {I : Type} {m : ℕ} {l : List Tag} {f : I ≃ Fin l.length} {t : I → Tag}
lemma readout (hl : l = List.ofFn (fun j => t (f.symm j))) (x : I) :
    l.get (f x) = t x := by
  have ht : ∀ j, l.get j = t (f.symm j) := by
    exact fun j => congrFun (List.ofFn_injective ((List.ofFn_get l).trans hl)) j
  simpa using ht (f x)

lemma masked (hl : l = List.ofFn (fun j => t (f.symm j))) (S : Set I) (p : Tag → Prop)
    (hp : ∀ i, p (t i) ↔ i ∈ S) : l.map (fun z => decide (p z)) = Bundle.mask f S := by
  refine (congrArg (fun l => l.map fun z => decide (p z)) hl).trans ?_
  rw [List.map_ofFn]
  apply congrArg List.ofFn
  funext i
  exact decide_eq_decide.mpr (hp _)
end
end RateCut.Cert.Fold
