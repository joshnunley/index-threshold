import Programs.After

/-! Finite templates with a global part and a copy of each local colour
    at every input vertex. A row may use both equality and the original bit. -/
namespace RateCut.Cert.Palette
open Primrec
open scoped Classical
noncomputable section

abbrev Cell := ℕ × ℕ
abbrev Query := ℕ × ℕ × Bool × Bool

variable {C : Type} [Fintype C]

def index (c : C) : ℕ := (Fintype.equivFin C c).val

@[simp] lemma index_eq (x y : C) : index x = index y ↔ x = y := by simp [index,Fin.val_inj]

def layer (live : C → Prop) (m : ℕ) : List Cell :=
  (((Fold.collect (fun c => ¬ live c) index).map fun t => (0,t)) ++
    (List.range m).flatMap fun i => (Fold.collect live index).map fun t => (i,t)).dedup

def book (rule : C → C → Bool → Bool → Prop) : List Query :=
  Fold.collect (fun t : C × C × Bool × Bool => rule t.1 t.2.1 t.2.2.1 t.2.2.2)
    (fun t => (index t.1,index t.2.1,t.2.2))

lemma in_book (r : C → C → Bool → Bool → Prop) (x y : C) (a b : Bool) :
    (index x,index y,a,b) ∈ book r ↔ r x y a b := by
  simp only [book,Fold.mem_collect]
  constructor
  · rintro ⟨⟨u,v,s,t⟩,h,hv⟩
    simp only [Prod.mk.injEq,index_eq] at hv
    obtain ⟨rfl,rfl,rfl,rfl⟩ := hv
    exact h
  intro h
  exact ⟨(x,y,a,b),h,rfl⟩

def bit (r : List Query) (p : MatrixCode) (x y : Cell) : Prop :=
  (x.2,y.2,decide (x.1 = y.1),Padding.arc p x.1 y.1) ∈ r

def emit (live : C → Prop) (rule : C → C → Bool → Bool → Prop)
    (p : MatrixCode) : MatrixCode :=
  let l := layer live p.1
  (l.length,l.map fun x => l.map fun y => decide (bit (book rule) p x y))

lemma player (live : C → Prop) : Primrec (layer live) := by
  have h : Primrec₂ (fun _ : ℕ => fun i : ℕ =>
      (Fold.collect live index).map fun t => (i,t)) :=
    list_map (const (Fold.collect live index)) (show Primrec₂
      (fun a : ℕ × ℕ => fun v : ℕ => (a.2,v)) from (snd.comp fst).pair snd)
  exact Bundle.unique.comp (list_append.comp (const _) (list_flatMap list_range h))

lemma pbit {α : Type} [Primcodable α] {p : α → MatrixCode} {x y : α → Cell} (r : List Query)
    (hp : Primrec p) (hx : Primrec x) (hy : Primrec y) :
    PrimrecPred (fun a => bit r (p a) (x a) (y a)) :=
  Bundle.contains ((snd.comp hx).pair ((snd.comp hy).pair
    (((Primrec.eq.comp (fst.comp hx) (fst.comp hy)).decide).pair
    (Padding.arc_primitive hp (fst.comp hx) (fst.comp hy))))) (const r)

theorem primitive (live : C → Prop) (r : C → C → Bool → Bool → Prop) :
    Primrec (emit live r) := by
  have hl : Primrec (fun p : MatrixCode => layer live p.1) := (player live).comp fst
  have h : Primrec₂ (fun p : MatrixCode => fun x =>
      (layer live p.1).map fun y => decide (bit (book r) p x y)) :=
    list_map (hl.comp fst) (show Primrec₂ (fun a : MatrixCode × Cell =>
      fun y => decide (bit (book r) a.1 a.2 y)) from
      (pbit (book r) (fst.comp fst) (snd.comp fst) snd).decide)
  exact (list_length.comp hl).pair (list_map hl h)

end
end RateCut.Cert.Palette
