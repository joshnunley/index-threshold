import Programs.Palette

namespace RateCut.Cert.Palette
open scoped Classical
noncomputable section

variable {G H : Graph} {m : ℕ} {C : Type} [Fintype C]
    (live : C → Prop) (r : C → C → Bool → Bool → Prop)

def coord {I : Type} (e : I ≃ Fin m) : Option I → ℕ
  | none => 0
  | some i => (e i).val

def cell {I : Type} (e : I ≃ Fin m) (c : C) (x : Option I) : Cell :=
  (coord e x,index c)

theorem coded (e : G.D ≃ Fin m) (a : H.D → C) (u : H.D → Option G.D)
    (inj : ∀ x y, a x = a y → u x = u y → x = y)
    (loc : ∀ x, live (a x) ↔ (u x).isSome = true)
    (fixed : ∀ c, ¬live c → ∃ x, a x = c ∧ u x = none)
    (localize : ∀ c, live c → ∀ i, ∃ x, a x = c ∧ u x = some i)
    (link : ∀ x y, r (a x) (a y) (decide (coord e (u x) = coord e (u y)))
        (Padding.arc (matrix G e) (coord e (u x)) (coord e (u y))) ↔ y ∈ H.miss x) :
    Padding.numbered H (emit live r (matrix G e)) := by
  let t := fun x => cell e (a x) (u x)
  have ht : Function.Injective t := by
    intro x y h
    have hc : a x = a y := (index_eq _ _).mp (Prod.mk.inj h).2
    have hp : (u x).isSome = true ↔ (u y).isSome = true := by rw [←loc,←loc,hc]
    refine inj x y hc ?_
    have he : coord e (u x) = coord e (u y) := (Prod.mk.inj h).1
    cases hx : u x <;> cases hy : u y <;> simp [hx,hy,coord,Fin.val_inj] at hp he ⊢
    exact he
  let l := layer live m
  have cover (w : Cell) : w ∈ l ↔ ∃ x, t x = w := by
    simp only [l,layer,List.mem_dedup,List.mem_append,List.mem_flatMap,List.mem_range,
      List.mem_map,Fold.mem_collect]
    constructor
    · rintro (⟨_,⟨c,hc,rfl⟩,rfl⟩|⟨j,hj,_,⟨c,hc,rfl⟩,rfl⟩)
      · obtain ⟨x,hx,hu⟩ := fixed c hc
        exact ⟨x,by simp [t,cell,hx,hu,coord]⟩
      obtain ⟨x,hx,hu⟩ := localize c hc (e.symm ⟨j,hj⟩)
      exact ⟨x,by simp [t,cell,hx,hu,coord]⟩
    rintro ⟨x,rfl⟩
    cases hu : u x with
    | none =>
      exact .inl ⟨_,⟨a x,by simp [loc,hu],rfl⟩,by simp [t,cell,hu,coord]⟩
    | some i =>
      exact .inr ⟨_,(e i).isLt,_,⟨a x,by simp [loc,hu],rfl⟩,by simp [t,cell,hu,coord]⟩
  obtain ⟨f,hf⟩ := Bundle.order_of l t ht (List.nodup_dedup _) cover
  refine ⟨_,f,Prod.ext rfl ?_⟩
  let tab := fun b : List Cell => b.map fun x => b.map fun y =>
    decide (bit (book r) (matrix G e) x y)
  refine (congrArg tab hf).trans ?_
  dsimp only [tab,matrix,bits]
  rw [List.map_ofFn]
  apply congrArg List.ofFn
  funext i
  simp only [Function.comp_apply,List.map_ofFn]
  apply congrArg List.ofFn
  funext j
  apply decide_eq_decide.mpr
  exact (in_book r _ _ _ _).trans (link (f.symm i) (f.symm j))
end
end RateCut.Cert.Palette
