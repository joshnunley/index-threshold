import Programs.Bundle
import Programs.Canonical

/-! From a table of receiver requests to the numbered unicast graph. -/
namespace RateCut.Cert.Bundle
open scoped Classical
noncomputable section

lemma order_of {I T : Type} (l : List T) (t : I → T) (inj : Function.Injective t)
    (nodup : l.Nodup) (cover : ∀ x, x ∈ l ↔ ∃ i, t i = x) :
    ∃ e : I ≃ Fin l.length, l = List.ofFn (fun k => t (e.symm k)) := by
  choose f h using fun k : Fin l.length => (cover _).mp (l.get_mem k)
  have hf : Function.Bijective f := by
    constructor
    · intro i j eq
      exact nodup.get_inj_iff.mp (by rw [← h i,← h j,eq])
    intro i
    obtain ⟨k,hk⟩ := List.mem_iff_get.mp ((cover _).mpr ⟨i,rfl⟩)
    exact ⟨k,inj ((h k).trans hk)⟩
  refine ⟨(Equiv.ofBijective f hf).symm,?_⟩
  change l = List.ofFn (fun k => t (f k))
  simp only [h,List.ofFn_get]

variable {I : Type} {n k : ℕ} (e : I ≃ Fin n)
def mask (J : Set I) : Bits := List.ofFn fun i => decide (e.symm i ∈ J)

@[simp] lemma bit (J : Set I) (i : I) :
    (mask e J).getD (e i).val false = true ↔ i ∈ J := by
  simp [mask,List.getD_eq_getElem?_getD]

lemma inj_mask : Function.Injective (mask e) := by
  intro J K h
  ext i
  rw [← bit e J,← bit e K,h]

lemma all_masks (b : Bits) (hb : b.length = n) : ∃ J, mask e J = b := by
  refine ⟨{i | b.getD (e i).val false = true}, ?_⟩
  apply List.ext_getElem
  · simp [mask,hb]
  intro j hj hj'
  simp [mask,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj']

def tok : Clones.Pos I k → Token
  | (i,.inl J) => ((e i).val,false,mask e J,0)
  | (i,.inr t) => ((e i).val,true,[],t.val)

lemma inj_tok : Function.Injective (tok (k:=k) e) := by
  rintro ⟨i,J|t⟩ ⟨j,K|s⟩ <;> simp [tok,Fin.val_inj,(inj_mask e).eq_iff]

lemma cover (x : Token) : x ∈ (rows n k).dedup ↔
    ∃ i : Clones.Pos I k, tok e i = x := by
  simp only [List.mem_dedup,rows,List.mem_flatMap,List.mem_range,List.mem_append,
    List.mem_map,mem_enum]
  constructor
  · rintro ⟨j,hj,H⟩
    obtain ⟨i,hi⟩ := e.surjective ⟨j,hj⟩
    rcases H with ⟨b,hb,rfl⟩ | ⟨t,ht,rfl⟩
    · obtain ⟨J,rfl⟩ := all_masks e b hb
      exact ⟨(i,.inl J),by simp [tok,hi]⟩
    exact ⟨(i,.inr ⟨t,ht⟩),by simp [tok,hi]⟩
  rintro ⟨⟨i,J|t⟩,rfl⟩
  · exact ⟨_,(e i).isLt,Or.inl ⟨mask e J,by simp [mask],rfl⟩⟩
  exact ⟨_,(e i).isLt,Or.inr ⟨_,t.isLt,rfl⟩⟩

def exact_table (c : Spec) (G : Game I) : Prop :=
  ∀ i J, ((e i).val,mask e J) ∈ c.2 ↔ i ∉ J ∧ G i J

lemma arcs {G : Game I} {c : Spec} (h : exact_table e c G)
    (x y : Clones.Pos I k) :
    arc c (tok e x) (tok e y) ↔ y ∈ Clones.miss G k x := by
  rcases x with ⟨i,J|t⟩
  · by_cases H : i ∉ J ∧ G i J <;> rcases y with ⟨j,K|s⟩ <;>
      simp [arc,tok,-List.getD_eq_getElem?_getD,h _ _,Clones.miss,H,Clones.bundle,Clones.cl]
  rcases y with ⟨j,K|s⟩ <;>
    simp [arc,tok,Clones.miss,Clones.key,Clones.row,Fin.val_inj]

def represents (A : Board) (c : Spec) := ∃ f : A.D ≃ Fin c.1, exact_table f c A.game

theorem correct {A : Board} {c : Spec} (h : represents A c) (r : ℕ) :
    Padding.numbered (A.unicast r) (output r c) := by
  obtain ⟨f,hf⟩ := h
  let l := (rows c.1 r).dedup
  obtain ⟨b,hb⟩ := order_of l (tok f) (inj_tok f) (List.nodup_dedup _) (cover f)
  refine ⟨_,b,Prod.ext rfl ?_⟩
  let tab := fun t : List Token => t.map fun x => t.map fun y => decide (arc c x y)
  refine (congrArg tab hb).trans ?_
  dsimp only [tab,matrix,bits]
  rw [List.map_ofFn]
  apply congrArg List.ofFn
  funext i
  simp only [Function.comp_apply,List.map_ofFn]
  apply congrArg List.ofFn
  funext j
  exact decide_eq_decide.mpr (arcs f hf (b.symm i) (b.symm j))

theorem computed {X : ℕ → Board} {c : ℕ → Spec} {r : ℕ → ℕ}
    (hc : Computable c) (hr : Computable r) (h : ∀ i, represents (X i) (c i)) :
    Computable (fun i => Cert.encode Padding.order ((X i).unicast (r i))) :=
  Padding.computable_codes (p:=fun i => output (r i) (c i))
    (primitive.to_comp.comp hr hc) (fun i => correct (h i) (r i))

theorem composed {X : ℕ → Board} {c : ℕ → Spec} {r j : ℕ → ℕ}
    (hc : Computable c) (hr : Computable r) (h : ∀ i, represents (X i) (c i))
    (hj : Computable j) :
    Computable (fun i => Cert.encode Padding.order (((X i).unicast (r i)).shift (j i))) ∧
    Computable (fun i => Cert.encode Padding.order
      (((X i).unicast (r i)).reciprocal.shift (j i))) :=
  Padding.final_codes (p:=fun i => output (r i) (c i))
    (primitive.to_comp.comp hr hc) (fun i => correct (h i) (r i)) hj

end
end RateCut.Cert.Bundle
