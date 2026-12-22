import Programs.Listed

/-! The eleven private vertices per request of the mirror graph, from a matrix. -/

namespace RateCut.Cert.Reflect
open Mirror Mirror.Label
open scoped Classical
noncomputable section

abbrev Token := ℕ × ℕ

def mark (l : Label) : ℕ := Palette.index l + 1

lemma mark_eq (l m : Label) : mark l = mark m ↔ l = m := by simp [mark]

/-- All pairs of adjacent private labels. This is a constant. -/
def book : List Token := Fold.collect (fun t : Label × Label => t.2 ∈ adj t.1)
  (fun t => (mark t.1,mark t.2))

lemma in_book (l m : Label) : (mark l,mark m) ∈ book ↔ m ∈ adj l := by
  simp only [book,Fold.mem_collect]
  constructor
  · rintro ⟨⟨a,b⟩,h,hv⟩
    simp only [Prod.mk.injEq,mark_eq] at hv
    obtain ⟨rfl,rfl⟩ := hv
    exact h
  intro h
  exact ⟨(l,m),h,rfl⟩

lemma book_pos {a b : ℕ} (h : (a,b) ∈ book) : 0 < a ∧ 0 < b := by
  simp only [book,Fold.mem_collect,Prod.mk.injEq] at h
  obtain ⟨_,_,rfl,rfl⟩ := h
  exact ⟨Nat.succ_pos _,Nat.succ_pos _⟩

/-- The old vertex `y` is missing at the private vertex `x`. -/
def shown (p : MatrixCode) (x y : Token) : Prop :=
  y.2 = 0 ∧ ((x.2 = mark u ∧ Padding.arc p x.1 y.1 = true) ∨
    (x.1 = y.1 ∧ (x.2 = mark c ∨ x.2 = mark v)))

def rule (p : MatrixCode) (x y : Token) : Prop :=
  shown p x y ∨ shown p y x ∨ (x.1 = y.1 ∧ (x.2,y.2) ∈ book)

def cells (n : ℕ) : List Token :=
  (List.range n).flatMap fun i => (List.range (Fintype.card Label+1)).map fun j => (i,j)

def program (p : MatrixCode) : MatrixCode := Listed.graph (cells p.1) (rule p)

theorem primitive : Primrec program := by
  apply Listed.primitive
  · unfold cells
    prim
  unfold rule shown
  prim

variable {G : Graph} {n : ℕ} (e : G.D ≃ Fin n)

def token : Place G.D → Token
  | .inl i => ((e i).val,0)
  | .inr (i,l) => ((e i).val,mark l)

lemma token_inj : Function.Injective (token e) := by
  rintro (i|⟨i,l⟩) (j|⟨j,m⟩) h <;>
    simp_all [token,mark,Fin.val_inj]

lemma cover (x : Token) : x ∈ cells n ↔ ∃ i, token e i = x := by
  simp only [cells,List.mem_flatMap,List.mem_range,List.mem_map]
  constructor
  · rintro ⟨i,hi,j,hj,rfl⟩
    cases j with
    | zero => exact ⟨.inl (e.symm ⟨i,hi⟩),by simp [token]⟩
    | succ j =>
      refine ⟨.inr (e.symm ⟨i,hi⟩,(Fintype.equivFin Label).symm ⟨j,by omega⟩),?_⟩
      simp [token,mark,Palette.index]
  rintro ⟨i|⟨i,l⟩,rfl⟩
  · exact ⟨_,(e i).isLt,0,Nat.succ_pos _,rfl⟩
  exact ⟨_,(e i).isLt,_,Nat.succ_lt_succ (Fintype.equivFin Label l).isLt,rfl⟩

lemma shown_old (i j : G.D) (l : Label) :
    shown (matrix G e) (token e (pt i l)) (token e (old j)) ↔ j ∈ Mirror.hidden G i l := by
  have ha := Padding.read_arc e (e i) (e j)
  simp only [Equiv.symm_apply_apply] at ha
  simp only [shown,token,pt,old,mark_eq,ha,decide_eq_true_eq,true_and,Fin.val_inj,
    EmbeddingLike.apply_eq_iff_eq]
  cases l <;> simp [Mirror.hidden,eq_comm]

lemma link (x y : Place G.D) :
    rule (matrix G e) (token e x) (token e y) ↔ y ∈ miss G x := by
  rcases x with i|⟨i,l⟩ <;> rcases y with j|⟨j,m⟩
  · have h₀ : (old j : Place G.D) ∉ miss G (old i) := basic
    refine iff_of_false ?_ h₀
    rintro (h|h|h)
    · simp [shown,token,mark] at h
    · simp [shown,token,mark] at h
    exact absurd (book_pos h.2).1 (lt_irrefl 0)
  · have h₀ : (pt j m : Place G.D) ∈ miss G (old i) ↔ i ∈ Mirror.hidden G j m :=
      ⟨fun h => across.mp (symmetric G (pt j m) (old i) h),
        fun h => symmetric G (old i) (pt j m) (across.mpr h)⟩
    refine Iff.trans ?_ h₀.symm
    rw [← shown_old e j i m]
    constructor
    · rintro (h|h|h)
      · simp [shown,token,mark] at h
      · exact h
      exact absurd (book_pos h.2).1 (lt_irrefl 0)
    exact fun h => .inr (.inl h)
  · refine Iff.trans ?_ (across (G:=G) (i:=i) (j:=j) (l:=l)).symm
    rw [← shown_old e i j l]
    constructor
    · rintro (h|h|h)
      · exact h
      · simp [shown,token,mark] at h
      exact absurd (book_pos h.2).2 (lt_irrefl 0)
    exact fun h => .inl h
  refine Iff.trans ?_ (same (G:=G) (i:=i) (j:=j) (l:=l) (m:=m)).symm
  constructor
  · rintro (h|h|⟨h,hb⟩)
    · simp [shown,token,mark] at h
    · simp [shown,token,mark] at h
    exact ⟨e.injective (Fin.ext h),(in_book _ _).mp hb⟩
  rintro ⟨rfl,h⟩
  exact .inr (.inr ⟨rfl,(in_book _ _).mpr h⟩)

theorem correct {p : MatrixCode} (h : Padding.numbered G p) :
    Padding.numbered (Mirror.graph G) (program p) := by
  obtain ⟨n,e,rfl⟩ := h
  exact Listed.numbered (G:=Mirror.graph G) (token e) (token_inj e) (cover e) (link e)

end
end RateCut.Cert.Reflect
