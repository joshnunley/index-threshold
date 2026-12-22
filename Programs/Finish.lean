import Programs.Padding

/-! Reciprocal closure of the missing relation followed by final padding. -/
namespace RateCut.Cert.Padding
open Primrec
open scoped Classical
noncomputable section

def arc (p : MatrixCode) (i j : ℕ) := (p.2.getD i []).getD j false

def close (p : MatrixCode) : MatrixCode :=
  (p.1,(List.range p.1).map fun i =>
    (List.range p.1).map fun j => arc p i j || arc p j i)

lemma arc_primitive {α : Type} [Primcodable α] {p : α → MatrixCode} {i j : α → ℕ}
    (hp : Primrec p) (hi : Primrec i) (hj : Primrec j) :
    Primrec (fun a => arc (p a) (i a) (j a)) :=
  (list_getD false).comp ((list_getD []).comp (snd.comp hp) hi) hj

theorem close_primitive : Primrec close := by
  let g (t : MatrixCode × ℕ) (j) := arc t.1 t.2 j || arc t.1 j t.2
  have hg : Primrec₂ g := Primrec.or.comp
    (arc_primitive (fst.comp fst) (snd.comp fst) snd)
    (arc_primitive (fst.comp fst) snd (snd.comp fst))
  have h : Primrec₂ (fun p : MatrixCode => fun i => (List.range p.1).map (g (p,i))) :=
    list_map (list_range.comp (fst.comp fst)) hg
  exact fst.pair (list_map (list_range.comp fst) h)

variable {G : Graph} {n : ℕ} (e : G.D ≃ Fin n)

lemma read_arc (i j : Fin n) :
    arc (matrix G e) i.val j.val = decide (e.symm j ∈ G.miss (e.symm i)) := by
  simp [arc,matrix,bits,List.getD_eq_getElem?_getD]

theorem reciprocal :
    close (matrix G e) = matrix G.reciprocal e := by
  have rows (f : ℕ → Bool) : (List.range n).map f = List.ofFn (fun j : Fin n => f j.val) := by
    apply List.ext_getElem (by simp)
    intro k h hk
    simp
  unfold close
  refine Prod.ext rfl ?_
  change (List.range n).map (fun i => (List.range n).map (fun j =>
    arc (matrix G e) i j || arc (matrix G e) j i)) = List.ofFn _
  apply List.ext_getElem (by simp)
  intro i h hi
  have lt : i < n := by simpa using h
  simp only [List.getElem_map,List.getElem_range,List.getElem_ofFn]
  rw [rows]
  unfold bits
  apply congrArg List.ofFn
  funext j
  let k : Fin n := ⟨i,lt⟩
  refine (congrArg₂ Bool.or (read_arc e k j) (read_arc e j k)).trans ?_
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true,decide_eq_true_eq]
  rfl

theorem finish {X : ℕ → Graph} {j : ℕ → ℕ} {p : ℕ → MatrixCode}
    (hp : Computable p) (hx : ∀ i, numbered (X i) (p i)) (hj : Computable j) :
    ∃ q : ℕ → ℕ, Computable q ∧ ∀ i,
      numbered ((X i).reciprocal.shift (j i)) (read (q i)) := by
  apply produce (close_primitive.to_comp.comp hp) _ hj
  intro i
  obtain ⟨m,f,h⟩ := hx i
  exact ⟨m,f,(congrArg close h).trans (reciprocal f)⟩

end
end RateCut.Cert.Padding
