import Programs.Explicit
import Programs.Prim

/-! A graph or a table of requests from a list of vertex tokens. A stage of the
    construction only has to list its tokens and decide its requests on them. -/

namespace RateCut.Cert.Listed
open scoped Classical
noncomputable section
variable {α β : Type} [Primcodable α] [Primcodable β]

def graph (l : List β) (r : β → β → Prop) : MatrixCode :=
  (l.dedup.length,l.dedup.map fun x => l.dedup.map fun y => decide (r x y))

theorem primitive {l : α → List β} {r : α → β → β → Prop} (hl : Primrec l)
    (hr : PrimrecPred fun t : (α × β) × β => r t.1.1 t.1.2 t.2) :
    Primrec fun a => graph (l a) (r a) := by
  unfold graph
  refine Primrec.pair (Prim.length (Prim.dedup hl)) (Prim.map (Prim.dedup hl)
    (Prim.map (Prim.dedup (hl.comp Primrec.fst)) (Prim.truth hr)))

omit [Primcodable β] in
theorem numbered {G : Graph} {l : List β} {r : β → β → Prop} (t : G.D → β)
    (inj : Function.Injective t) (cover : ∀ x, x ∈ l ↔ ∃ i, t i = x)
    (link : ∀ x y, r (t x) (t y) ↔ y ∈ G.miss x) : Padding.numbered G (graph l r) := by
  obtain ⟨f,hf⟩ := Bundle.order_of l.dedup t inj (List.nodup_dedup _)
    (fun x => by rw [List.mem_dedup,cover])
  refine ⟨_,f,Prod.ext rfl ?_⟩
  let tab := fun b : List β => b.map fun x => b.map fun y => decide (r x y)
  refine (congrArg tab hf).trans ?_
  dsimp only [tab,matrix,bits]
  rw [List.map_ofFn]
  apply congrArg List.ofFn
  funext i
  simp only [Function.comp_apply,List.map_ofFn]
  apply congrArg List.ofFn
  funext j
  exact decide_eq_decide.mpr (link _ _)

/-- Requests are given by a wanted token and the list of missing tokens. -/
def table (l : List β) (r : List (β × List β)) : Bundle.Spec :=
  (l.dedup.length,r.map fun z => (l.dedup.idxOf z.1,l.dedup.map fun y => decide (y ∈ z.2)))

theorem table_primitive {l : α → List β} {r : α → List (β × List β)} (hl : Primrec l)
    (hr : Primrec r) : Primrec fun a => table (l a) (r a) := by
  unfold table
  exact Primrec.pair (Prim.length (Prim.dedup hl)) (Prim.map hr (Primrec.pair
    (Prim.idxOf (Prim.first Primrec.snd) (Prim.dedup (hl.comp Primrec.fst)))
    (Prim.map (Prim.dedup (hl.comp Primrec.fst)) (Prim.truth
      (Prim.mem Primrec.snd (Prim.second (Prim.second Primrec.fst)))))))

omit [Primcodable β] in
theorem represents {A : Board} {l : List β} {r : List (β × List β)} (t : A.D → β)
    (inj : Function.Injective t) (cover : ∀ x, x ∈ l ↔ ∃ i, t i = x)
    (ask : ∀ x J, (∃ z ∈ r, z.1 = t x ∧ ∀ y, t y ∈ z.2 ↔ y ∈ J) ↔ x ∉ J ∧ A.game x J) :
    Bundle.represents A (table l r) := by
  obtain ⟨f,hf⟩ := Bundle.order_of l.dedup t inj (List.nodup_dedup _)
    (fun x => by rw [List.mem_dedup,cover])
  refine ⟨f,?_⟩
  intro x J
  rw [← ask]
  have at_x : l.dedup[(f x).val]'(f x).isLt = t x := by
    have h := congrArg (fun b : List β => b[(f x).val]?) hf
    simpa using h
  have pos (z : β) : l.dedup.idxOf z = (f x).val ↔ z = t x := by
    constructor
    · intro h
      have hz : l.dedup.idxOf z < l.dedup.length := h ▸ (f x).isLt
      rw [← at_x]
      simp only [← h]
      exact (List.getElem_idxOf hz).symm
    rintro rfl
    rw [← at_x]
    exact (List.nodup_dedup l).idxOf_getElem _ _
  have row (S : List β) : (l.dedup.map fun y => decide (y ∈ S)) = Bundle.mask f J ↔
      ∀ y, t y ∈ S ↔ y ∈ J := by
    have he : (l.dedup.map fun y => decide (y ∈ S)) =
        List.ofFn fun k => decide (t (f.symm k) ∈ S) := by
      refine (congrArg (List.map fun y => decide (y ∈ S)) hf).trans ?_
      rw [List.map_ofFn]
      rfl
    rw [he]
    unfold Bundle.mask
    rw [List.ofFn_inj,funext_iff]
    constructor
    · intro h y
      simpa using h (f y)
    intro h k
    exact decide_eq_decide.mpr (h _)
  simp only [table,List.mem_map,Prod.mk.injEq]
  exact exists_congr fun z => and_congr_right fun _ => and_congr (pos z.1) (row z.2)

end
end RateCut.Cert.Listed
