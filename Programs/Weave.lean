import Programs.Listed
import Programs.Links

/-! Incidence splitting from a matrix. The order at each vertex is the order of the
    row entries, so it can be computed. -/

namespace RateCut.Cert.Weave
open Ports Ports.Label
open scoped Classical
noncomputable section

abbrev Token := ℕ × ℕ × ℕ

def row (p : MatrixCode) (i : ℕ) : List ℕ :=
  (List.range p.1).filter fun j => decide (Padding.arc p i j = true)
def size (p : MatrixCode) (i : ℕ) : ℕ := (row p i).length + 1
def rank (p : MatrixCode) (i j : ℕ) : ℕ := (row p i).idxOf j

def cells (p : MatrixCode) : List Token :=
  (List.range p.1).flatMap fun i => (List.range (size p i)).flatMap fun j =>
    (List.range 4).map fun k => (i,j,k)

def same (x y : Token) : Prop := x.1 = y.1 ∧ x.2.1 = y.2.1
def next (p : MatrixCode) (x y : Token) : Prop :=
  x.1 = y.1 ∧ y.2.1 = (x.2.1+1) % size p x.1
def cross (p : MatrixCode) (x y : Token) : Prop :=
  Padding.arc p x.1 y.1 = true ∧ x.2.1 = rank p x.1 y.1 ∧ y.2.1 = rank p y.1 x.1

def rule (p : MatrixCode) (x y : Token) : Prop :=
  (x.2.2 = 0 ∧ 2 ≤ y.2.2 ∧ (same x y ∨ next p y x)) ∨
  (x.2.2 = 1 ∧ ((2 ≤ y.2.2 ∧ same x y) ∨ (y.2.2 = 1 ∧ cross p x y))) ∨
  (2 ≤ x.2.2 ∧ ((2 ≤ y.2.2 ∧ x.2.2 ≠ y.2.2 ∧ same x y) ∨
    (y.2.2 = 0 ∧ (same x y ∨ next p x y)) ∨ (y.2.2 = 1 ∧ same x y)))

def program (p : MatrixCode) : MatrixCode := Listed.graph (cells p) (rule p)

theorem primitive : Primrec program := by
  apply Listed.primitive
  · unfold cells size row
    prim
  unfold rule same next cross rank size row
  prim

variable {G : Graph} {n : ℕ} (e : G.D ≃ Fin n)

lemma arc_iff (i j : G.D) :
    Padding.arc (matrix G e) (e i) (e j) = true ↔ j ∈ G.miss i := by
  rw [Padding.read_arc]
  simp

lemma in_row (i : G.D) (k : ℕ) :
    k ∈ row (matrix G e) (e i) ↔ ∃ j ∈ G.miss i, (e j).val = k := by
  simp only [row,List.mem_filter,List.mem_range,decide_eq_true_eq]
  constructor
  · rintro ⟨hk,h⟩
    have hk' : k < n := hk
    refine ⟨e.symm ⟨k,hk'⟩,(arc_iff e i _).mp ?_,by simp⟩
    simpa using h
  rintro ⟨j,hj,rfl⟩
  exact ⟨(e j).isLt,(arc_iff e i j).mpr hj⟩

lemma row_nodup (p : MatrixCode) (i : ℕ) : (row p i).Nodup := List.nodup_range.filter _

theorem order (i : G.D) : ∃ f : G.miss i ≃ Fin (Fintype.card (G.miss i)),
    ∀ j, (f j).val = rank (matrix G e) (e i) (e j) := by
  let l := row (matrix G e) (e i)
  let g : G.miss i → Fin l.length := fun j =>
    ⟨l.idxOf (e j).val,List.idxOf_lt_length_iff.mpr ((in_row e i _).mpr ⟨j,j.property,rfl⟩)⟩
  have hg : Function.Bijective g := by
    constructor
    · intro j k h
      have h' : l.idxOf (e j).val = l.idxOf (e k).val := congrArg Fin.val h
      have hj : (e j).val ∈ l := (in_row e i _).mpr ⟨j,j.property,rfl⟩
      exact Subtype.ext (e.injective (Fin.ext ((List.idxOf_inj hj).mp h')))
    intro k
    obtain ⟨j,hj,hk⟩ := (in_row e i _).mp (l.get_mem k)
    refine ⟨⟨j,hj⟩,Fin.ext ?_⟩
    change l.idxOf (e j).val = k.val
    rw [hk]
    exact (row_nodup _ _).idxOf_getElem _ _
  have hc : l.length = Fintype.card (G.miss i) := by
    rw [Fintype.card_congr (Equiv.ofBijective g hg),Fintype.card_fin]
  exact ⟨(Equiv.ofBijective g hg).trans (finCongr hc),fun j => rfl⟩

lemma size_ok (i : G.D) : size (matrix G e) (e i) = Size G i := by
  obtain ⟨f,hf⟩ := order e i
  unfold size Size
  congr 1
  let l := row (matrix G e) (e i)
  have hn : (Finset.image (fun j : G.miss i => (e j).val) Finset.univ) = l.toFinset := by
    ext k
    simp only [Finset.mem_image,Finset.mem_univ,true_and,List.mem_toFinset,Subtype.exists,l,in_row,
      exists_prop]
  have h := congrArg Finset.card hn
  rw [Finset.card_image_of_injective _ (fun a b h => Subtype.ext (e.injective (Fin.ext h))),
    Finset.card_univ,List.toFinset_card_of_nodup (row_nodup _ _)] at h
  exact h.symm

def num : Label → ℕ
  | main => 0
  | leaf => 1
  | pin true => 2
  | pin false => 3

lemma num_inj : Function.Injective num := by
  rintro (_|_|(_|_)) (_|_|(_|_)) h <;> simp_all [num]

def token (x : At G) : Token := ((e x.1.1).val,x.1.2.val,num x.2)

lemma node_eq (k l : Node G) :
    k = l ↔ (e k.1).val = (e l.1).val ∧ k.2.val = l.2.val := by
  constructor
  · rintro rfl
    exact ⟨rfl,rfl⟩
  rcases k with ⟨i,a⟩
  rcases l with ⟨j,b⟩
  rintro ⟨h,h'⟩
  obtain rfl : i = j := e.injective (Fin.ext h)
  exact congrArg (Sigma.mk i) (Fin.ext h')

lemma succ_val (k : Node G) :
    (succ k).2.val = (k.2.val+1) % size (matrix G e) (e k.1) := by
  rw [size_ok]
  change (k.2+1).val = _
  rw [Fin.val_add,Fin.coe_ofNat_eq_mod,Nat.add_mod_mod]

lemma next_iff (k l : Node G) (a b : Label) :
    next (matrix G e) (token e (k,a)) (token e (l,b)) ↔ l = succ k := by
  rw [node_eq e l (succ k),succ_val e k]
  exact and_congr_left' ⟨Eq.symm,Eq.symm⟩

lemma same_iff (k l : Node G) (a b : Label) :
    same (token e (k,a)) (token e (l,b)) ↔ k = l := (node_eq e k l).symm

lemma token_inj : Function.Injective (token e) := by
  rintro ⟨k,a⟩ ⟨l,b⟩ h
  have h₁ := (Prod.mk.inj h).1
  have h₂ := Prod.mk.inj (Prod.mk.inj h).2
  exact Prod.ext ((node_eq e k l).mpr ⟨h₁,h₂.1⟩) (num_inj h₂.2)

lemma cover (x : Token) : x ∈ cells (matrix G e) ↔ ∃ i, token e i = x := by
  simp only [cells,List.mem_flatMap,List.mem_range,List.mem_map]
  constructor
  · rintro ⟨i,hi,j,hj,k,hk,rfl⟩
    have hi' : i < n := hi
    obtain ⟨a,rfl⟩ : ∃ a, (e a).val = i := ⟨e.symm ⟨i,hi'⟩,by simp⟩
    rw [size_ok] at hj
    have hl : ∃ q : Label, num q = k := by
      interval_cases k
      exacts [⟨main,rfl⟩,⟨leaf,rfl⟩,⟨pin true,rfl⟩,⟨pin false,rfl⟩]
    obtain ⟨q,rfl⟩ := hl
    exact ⟨(⟨a,⟨j,hj⟩⟩,q),rfl⟩
  rintro ⟨⟨⟨i,j⟩,q⟩,rfl⟩
  refine ⟨_,(e i).isLt,j.val,?_,num q,?_,rfl⟩
  · rw [size_ok]
    exact j.isLt
  rcases q with _|_|(_|_) <;> simp [num]

variable (s : Sym G) (o : Links.Order G)
  (ho : ∀ i j, (o i j).val = rank (matrix G e) (e i) (e j))

include ho in
lemma cross_iff (k l : Node G) (a b : Label) :
    cross (matrix G e) (token e (k,a)) (token e (l,b)) ↔ l ∈ Links.ext o s k := by
  constructor
  · rintro ⟨h,hk,hl⟩
    have hj := (arc_iff e k.1 l.1).mp h
    refine ⟨⟨k.1,l.1,hj⟩,?_,?_⟩
    · refine (node_eq e _ _).mpr ⟨rfl,?_⟩
      exact hk.trans (ho k.1 ⟨l.1,hj⟩).symm
    refine (node_eq e _ _).mpr ⟨rfl,?_⟩
    exact hl.trans (ho l.1 ⟨k.1,s _ _ hj⟩).symm
  rintro ⟨⟨i,j,hj⟩,rfl,rfl⟩
  exact ⟨(arc_iff e i j).mpr hj,ho i ⟨j,hj⟩,ho j ⟨i,s _ _ hj⟩⟩

lemma in_pair (k l : Node G) (a : Label) :
    ((l,a) : At G) ∈ pair k ↔ l = k ∧ 2 ≤ num a := by
  rcases a with _|_|(_|_) <;> simp [pair,p,num]

lemma in_line (k l : Node G) (a : Label) :
    ((l,a) : At G) ∈ line k ↔ (num a = 0 ∧ (l = k ∨ l = succ k)) ∨ (num a = 1 ∧ l = k) := by
  rcases a with _|_|(_|_) <;> simp [line,m,Ports.l,num]

include ho in
theorem link (x y : At G) :
    rule (matrix G e) (token e x) (token e y) ↔ y ∈ Links.miss o s x := by
  rcases x with ⟨k,a⟩
  rcases y with ⟨l,b⟩
  have hs (a b : Label) : same (token e (k,a)) (token e (l,b)) ↔ l = k :=
    (same_iff e k l a b).trans eq_comm
  have hn (a b : Label) := next_iff e k l a b
  have hp (a b : Label) := next_iff e l k a b
  have hx (a b : Label) := cross_iff e s o ho k l a b
  have back : l = pred k ↔ k = succ l :=
    ⟨fun h => by rw [h,next_back],fun h => by rw [h,back_next]⟩
  have hl (b : Label) : ((l,b) : At G) ∈ Ports.l '' Links.ext o s k ↔
      num b = 1 ∧ l ∈ Links.ext o s k := by
    rcases b with _|_|(_|_) <;> simp [Ports.l,num]
  unfold rule
  rw [hs,hn,hp,hx]
  change ((num a = 0 ∧ 2 ≤ num b ∧ _) ∨ (num a = 1 ∧ ((2 ≤ num b ∧ _) ∨ (num b = 1 ∧ _))) ∨
    (2 ≤ num a ∧ ((2 ≤ num b ∧ num a ≠ num b ∧ _) ∨ (num b = 0 ∧ _) ∨ (num b = 1 ∧ _)))) ↔ _
  rcases a with _|_|(_|_) <;> rcases b with _|_|(_|_) <;>
    simp [Links.miss,in_pair,in_line,hl,back,num,p]

theorem correct {q : MatrixCode} (s : Sym G) (h : Padding.numbered G q) :
    ∃ o : Links.Order G, Padding.numbered (Links.graph o s) (program q) := by
  obtain ⟨n,e,rfl⟩ := h
  choose o ho using order e
  exact ⟨o,Listed.numbered (G:=Links.graph o s) (token e) (token_inj e) (cover e)
    (link e s o ho)⟩

end
end RateCut.Cert.Weave
