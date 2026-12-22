import Programs.Finish
import LP.Quantifiers

/-! Canonical coding of numbered graph outputs. The search is finite.
    It is only used to demonstrate computability. -/
namespace RateCut.Cert.Padding
open Primrec
open scoped Classical
noncomputable section

abbrev Word := List ℕ

def choices (n : ℕ) : ℕ → List Word
  | 0 => [[]]
  | k+1 => (choices n k).flatMap fun v => (List.range n).map fun j => j :: v

theorem choices_primitive : Primrec₂ choices := by
  let h (n : ℕ) (t : ℕ × List Word) :=
    t.2.flatMap fun v => (List.range n).map fun j => j :: v
  have body : Primrec₂ (fun p : ℕ × ℕ × List Word =>
      fun v => (List.range p.1).map fun j => j :: v) :=
    list_map (list_range.comp (fst.comp fst))
      (show Primrec₂ (fun p : (ℕ × ℕ × List Word) × Word => fun j => j :: p.2) from
        list_cons.comp snd (snd.comp fst))
  have step : Primrec₂ h := list_flatMap (snd.comp snd) body
  apply (nat_rec (const ([[]] : List Word)) step).of_eq
  intro n k
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [choices]
    exact congrArg (fun l : List Word =>
      l.flatMap fun v => (List.range n).map fun j => j :: v) ih

lemma listed {n k : ℕ} (f : Fin k → Fin n) :
    List.ofFn (fun j => (f j).val) ∈ choices n k := by
  induction k with
  | zero => simp [choices]
  | succ k ih =>
    rw [choices,List.ofFn_succ]
    exact List.mem_flatMap.mpr ⟨_,ih (fun i => f i.succ),
      List.mem_map.mpr ⟨_,List.mem_range.mpr (f 0).isLt,rfl⟩⟩

def valid (n : ℕ) (v : Word) :=
  ∀ i ∈ List.range n, v.getD i n < n ∧
    ∀ j ∈ List.range n, v.getD i n = v.getD j n → i = j

theorem valid_pred : PrimrecRel valid := by
  let Q (x : (ℕ × Word) × ℕ) (j : ℕ) :=
    x.1.2.getD x.2 x.1.1 = x.1.2.getD j x.1.1 → x.2 = j
  have get {α : Type} [Primcodable α] {v : α → Word} {i n : α → ℕ}
      (hv : Primrec v) (hi : Primrec i) (hn : Primrec n) :
      Primrec (fun x => (v x).getD (i x) (n x)) := by
    simp only [List.getD_eq_getElem?_getD]
    exact option_getD.comp (list_getElem?.comp hv hi) hn
  have q : PrimrecRel Q :=
    implies (Primrec.eq.comp
      (get (snd.comp (fst.comp fst)) (snd.comp fst) (fst.comp (fst.comp fst)))
      (get (snd.comp (fst.comp fst)) snd (fst.comp (fst.comp fst))))
      (Primrec.eq.comp (snd.comp fst) snd)
  let P (x : ℕ × Word) (i : ℕ) :=
    x.2.getD i x.1 < x.1 ∧ ∀ j ∈ List.range x.1, Q (x,i) j
  exact universal (p:=P) (list_range.comp fst)
    ((nat_lt.comp (get (snd.comp fst) snd (fst.comp fst)) (fst.comp fst)).and
      (universal (p:=Q) (list_range.comp (fst.comp fst)) q))

variable {n : ℕ} {v : Word}

def asPerm (h : valid n v) : Equiv.Perm (Fin n) := by
  let f : Fin n → Fin n := fun i =>
    ⟨v.getD i.val n,(h _ (List.mem_range.mpr i.isLt)).1⟩
  have inj : Function.Injective f := by
    intro i j he
    exact Fin.ext ((h _ (List.mem_range.mpr i.isLt)).2 _ (List.mem_range.mpr j.isLt)
      (congrArg Fin.val he))
  exact Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj)

def word (π : Equiv.Perm (Fin n)) := List.ofFn fun i => (π i).val

lemma is_valid (π : Equiv.Perm (Fin n)) : valid n (word π) := by
  intro i hi
  have h := List.mem_range.mp hi
  constructor
  · simp [word,List.getD_eq_getElem?_getD,h]
  intro j hj he
  have t := List.mem_range.mp hj
  have he' : (π ⟨i,h⟩).val = (π ⟨j,t⟩).val := by
    simpa [word,List.getD_eq_getElem?_getD,h,t] using he
  exact congrArg Fin.val (π.injective (Fin.ext he'))

lemma perm_word (π : Equiv.Perm (Fin n)) : asPerm (is_valid π) = π := by
  ext i
  change (word π).getD i.val n = _
  simp [word,List.getD_eq_getElem?_getD]

def relabel (p : MatrixCode) (v : Word) : MatrixCode :=
  (p.1, (List.range p.1).map fun i =>
    (List.range p.1).map fun j => arc p (v.getD i p.1) (v.getD j p.1))

def candidate (p : MatrixCode) (v : Word) :=
  if valid p.1 v then Encodable.encode (relabel p v) else Encodable.encode p

theorem relabel_primitive : Primrec₂ relabel := by
  have get {α : Type} [Primcodable α] {a : α → MatrixCode × Word} {i : α → ℕ}
      (ha : Primrec a) (hi : Primrec i) :
      Primrec (fun x => (a x).2.getD (i x) (a x).1.1) := by
    simp only [List.getD_eq_getElem?_getD]
    exact option_getD.comp (list_getElem?.comp (snd.comp ha) hi) (fst.comp (fst.comp ha))
  let W := MatrixCode × Word
  let f (a : W × ℕ) (j : ℕ) :=
    arc a.1.1 (a.1.2.getD a.2 a.1.1.1) (a.1.2.getD j a.1.1.1)
  have h : Primrec₂ f :=
    arc_primitive (fst.comp (fst.comp fst)) (get (fst.comp fst) (snd.comp fst))
      (get (fst.comp fst) snd)
  have row : Primrec₂ (fun t : W => fun i => (List.range t.1.1).map (f (t,i))) :=
    list_map (list_range.comp (fst.comp (fst.comp fst))) h
  exact (fst.comp fst).pair (list_map (list_range.comp (fst.comp fst)) row)

theorem cand_primitive : Primrec₂ candidate := by
  have h : Primrec (fun x : MatrixCode × Word => decide (valid x.1.1 x.2)) :=
    valid_pred.decide.comp (fst.comp fst) snd
  have k : Primrec (fun x : MatrixCode × Word => Encodable.encode (relabel x.1 x.2)) :=
    Primrec.encode.comp relabel_primitive
  apply (Primrec.cond h k (Primrec.encode.comp fst)).of_eq
  rintro ⟨p,w⟩
  by_cases h₀ : valid p.1 w <;> simp [candidate,h₀]

variable {G : Graph} (e : G.D ≃ Fin n)

lemma relabel_eq (h : valid n v) :
    relabel (matrix G e) v = matrix G (e.trans (asPerm h).symm) := by
  refine Prod.ext rfl ?_
  change (List.range n).map (fun i => (List.range n).map
    (fun j => arc (matrix G e) (v.getD i n) (v.getD j n))) = List.ofFn _
  apply List.ext_getElem (by simp)
  intro i hi _
  have lt : i < n := by simpa using hi
  simp only [List.getElem_map,List.getElem_range,List.getElem_ofFn]
  unfold bits
  apply List.ext_getElem (by simp)
  intro j hj _
  have jt : j < n := by simpa using hj
  simp only [List.getElem_map,List.getElem_range,List.getElem_ofFn]
  exact read_arc e (asPerm h ⟨i,lt⟩) (asPerm h ⟨j,jt⟩)

def legal (G : Graph) (n k : ℕ) :=
  ∃ f : G.D ≃ Fin n, k = Encodable.encode (matrix G f)

lemma legal_cand (v : Word) : legal G n (candidate (matrix G e) v) := by
  unfold candidate
  split
  · rename_i h
    exact ⟨_,congrArg Encodable.encode (relabel_eq e h)⟩
  exact ⟨e,rfl⟩

lemma hits (f : G.D ≃ Fin n) :
    ∃ w ∈ choices n n, candidate (matrix G e) w = Encodable.encode (matrix G f) := by
  let π : Equiv.Perm (Fin n) := f.symm.trans e
  refine ⟨word π,listed π,?_⟩
  rw [candidate,ite_eq_left (show valid (matrix G e).1 (word π) from is_valid π),relabel_eq e (is_valid π),perm_word]
  have eq : e.trans π.symm = f := by ext; simp [π]
  rw [eq]

def best (p : MatrixCode) (l : List Word) :=
  l.foldr (fun w t => min (candidate p w) t) (Encodable.encode p)

def canon (p : MatrixCode) := best p (choices p.1 p.1)

theorem canon_primitive : Primrec canon := by
  let f (p : MatrixCode) (t : Word × ℕ) := min (candidate p t.1) t.2
  have hf : Primrec₂ f := by
    have a : Primrec (fun p : MatrixCode × Word × ℕ => candidate p.1 p.2.1) :=
      cand_primitive.comp fst (fst.comp snd)
    have b : Primrec (fun p : MatrixCode × Word × ℕ => p.2.2) := snd.comp snd
    apply (Primrec.cond (nat_le.decide.comp a b) a b).of_eq
    rintro ⟨p,w,k⟩
    by_cases h : candidate p w ≤ k
    · simp [f,h]
    simp [f,h,min_eq_right (le_of_not_ge h)]
  exact list_foldr (choices_primitive.comp fst fst) Primrec.encode hf

lemma best_legal (l : List Word) : legal G n (best (matrix G e) l) := by
  induction l with
  | nil => exact ⟨e,rfl⟩
  | cons w l ih =>
    change legal G n (min (candidate (matrix G e) w) (best (matrix G e) l))
    rcases le_total (candidate (matrix G e) w) (best (matrix G e) l) with h|h
    · rw [min_eq_left h]; exact legal_cand e w
    rw [min_eq_right h]; exact ih

lemma best_le (p : MatrixCode) (l : List Word) (w : Word) (h : w ∈ l) :
    best p l ≤ candidate p w := by
  induction l with
  | nil => simp at h
  | cons t l ih =>
    change min _ (best p l) ≤ _
    rcases List.mem_cons.mp h with rfl|h
    · exact min_le_left _ _
    exact (min_le_right _ _).trans (ih h)

lemma canonical (f : G.D ≃ Fin n) :
    canon (matrix G e) ≤ Encodable.encode (matrix G f) := by
  obtain ⟨w,hw,he⟩ := hits e f
  rw [← he]
  exact best_le _ _ _ hw

def order : Numbering := fun H =>
  (best_legal (Fintype.equivFin H.D)
    (choices (Fintype.card H.D) (Fintype.card H.D))).choose

lemma unique_code (p : MatrixCode) (h : numbered G p) :
    canon p = Cert.encode order G := by
  obtain ⟨m,f,rfl⟩ := h
  have he : Fintype.card G.D = m := (Fintype.card_congr f).trans (Fintype.card_fin m)
  subst m
  apply le_antisymm (canonical f (order G))
  have h₀ : canon (matrix G (Fintype.equivFin G.D)) = Cert.encode order G :=
    (best_legal (Fintype.equivFin G.D)
      (choices (Fintype.card G.D) (Fintype.card G.D))).choose_spec
  obtain ⟨g,hg⟩ := best_legal f (choices (Fintype.card G.D) (Fintype.card G.D))
  exact h₀.ge.trans ((canonical (Fintype.equivFin G.D) g).trans_eq hg.symm)

theorem computable_codes {X : ℕ → Graph} {p : ℕ → MatrixCode}
    (hp : Computable p) (hx : ∀ i, numbered (X i) (p i)) :
    Computable (fun i => Cert.encode order (X i)) := by
  apply (canon_primitive.to_comp.comp hp).of_eq
  exact fun i => unique_code _ (hx i)

theorem final_codes {X : ℕ → Graph} {j : ℕ → ℕ} {p : ℕ → MatrixCode}
    (hp : Computable p) (hx : ∀ i, numbered (X i) (p i)) (hj : Computable j) :
    Computable (fun i => Cert.encode order ((X i).shift (j i))) ∧
    Computable (fun i => Cert.encode order ((X i).reciprocal.shift (j i))) := by
  constructor
  · obtain ⟨q,hq,h⟩ := produce hp hx hj
    exact computable_codes (read_primitive.to_comp.comp hq) h
  obtain ⟨q,hq,h⟩ := finish hp hx hj
  exact computable_codes (read_primitive.to_comp.comp hq) h

end
end RateCut.Cert.Padding
