import Programs.Weave

/-! The halving step as one program with the integer parameter as an input. The
    earlier table used a finite library for each fixed parameter. -/

namespace RateCut.Cert.Halve
open Half
open scoped Classical
noncomputable section

abbrev Token := ℕ × ℕ × ℕ × ℕ
abbrev Ask := Token × List Token

def ports (n : ℕ) : List (ℕ × ℕ) :=
  ((List.range 6).map fun k => (k+1,0)) ++
    (List.range 4).flatMap fun c => (List.range (n+1)).map fun j => (7+c,j)

def cells (n m : ℕ) : List Token :=
  (0,0,0,0) :: (List.range m).flatMap fun i => (List.range 2).flatMap fun b =>
    (ports n).map fun a => (i,b,a)

def side (i b : ℕ) : List Ask :=
  [((i,b,3,0),[(0,0,0,0)]),((i,b,4,0),[(0,0,0,0),(i,b,3,0)]),
    ((i,b,5,0),[(0,0,0,0),(i,b,3,0)]),((i,b,5,0),[(0,0,0,0),(i,b,4,0)])]

def veil (i b c : ℕ) : List Token :=
  if c = 0 then [(0,0,0,0),(i,b,3,0),(i,b,1,0),(i,b,2,0)]
  else if c = 1 then [(0,0,0,0),(i,b,4,0),(i,b,6,0)]
  else if c = 2 then [(i,b,1,0),(i,b,5,0),(i,b,6,0)]
  else [(0,0,0,0),(i,b,1,0),(i,b,2,0),(i,b,6,0)]

def others (n i b c j : ℕ) : List Token :=
  ((List.range (n+1)).filter fun k => decide (¬ k = j)).map fun k => (i,b,7+c,k)

def checks (n i b : ℕ) : List Ask :=
  (List.range 4).flatMap fun c => (List.range (n+1)).map fun j =>
    ((i,b,7+c,j),veil i b c ++ others n i b c j)

def link (p : MatrixCode) (i : ℕ) : List Ask :=
  [((i,0,1,0),[(i,1,1,0)]),((i,0,2,0),(Weave.row p i).map fun j => (j,0,1,0))]

def asks (n : ℕ) (p : MatrixCode) : List Ask :=
  ((cells n p.1).map fun x => (x,[])) ++ (List.range p.1).flatMap fun i =>
    link p i ++ (List.range 2).flatMap fun b => side i b ++ checks n i b

def table (n : ℕ) (p : MatrixCode) : Bundle.Spec := Listed.table (cells n p.1) (asks n p)

section
variable {α : Type} [Primcodable α]

theorem pports {n : α → ℕ} (hn : Primrec n) : Primrec fun a => ports (n a) := by
  have h : Primrec ports := by
    unfold ports
    prim
  exact h.comp hn

theorem pcells {n m : α → ℕ} (hn : Primrec n) (hm : Primrec m) :
    Primrec fun a => cells (n a) (m a) := by
  unfold cells
  refine Prim.cons (by prim) (Prim.flatMap (by prim) (Prim.flatMap (by prim)
    (Prim.map (pports ?_) (by prim))))
  exact hn.comp (by prim)

theorem plink {p : α → MatrixCode} {i : α → ℕ} (hp : Primrec p) (hi : Primrec i) :
    Primrec fun a => link (p a) (i a) := by
  have h : Primrec fun t : MatrixCode × ℕ => link t.1 t.2 := by
    unfold link Weave.row
    prim
  exact h.comp (hp.pair hi)

theorem pside {i b : α → ℕ} (hi : Primrec i) (hb : Primrec b) :
    Primrec fun a => side (i a) (b a) := by
  have h : Primrec fun t : ℕ × ℕ => side t.1 t.2 := by
    unfold side
    prim
  exact h.comp (hi.pair hb)

theorem pveil {i b c : α → ℕ} (hi : Primrec i) (hb : Primrec b) (hc : Primrec c) :
    Primrec fun a => veil (i a) (b a) (c a) := by
  have h : Primrec fun t : ℕ × ℕ × ℕ => veil t.1 t.2.1 t.2.2 := by
    unfold veil
    prim
  exact h.comp (hi.pair (hb.pair hc))

theorem pothers {n i b c j : α → ℕ} (hn : Primrec n) (hi : Primrec i) (hb : Primrec b)
    (hc : Primrec c) (hj : Primrec j) :
    Primrec fun a => others (n a) (i a) (b a) (c a) (j a) := by
  have h : Primrec fun t : ℕ × ℕ × ℕ × ℕ × ℕ =>
      others t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2 := by
    unfold others
    prim
  exact h.comp (hn.pair (hi.pair (hb.pair (hc.pair hj))))

theorem pchecks {n i b : α → ℕ} (hn : Primrec n) (hi : Primrec i) (hb : Primrec b) :
    Primrec fun a => checks (n a) (i a) (b a) := by
  have h : Primrec fun t : ℕ × ℕ × ℕ => checks t.1 t.2.1 t.2.2 := by
    unfold checks
    refine Prim.flatMap (by prim) (Prim.map (by prim) (Primrec.pair (by prim)
      (Prim.append (pveil ?_ ?_ ?_) (pothers ?_ ?_ ?_ ?_ ?_)))) <;> prim
  exact h.comp (hn.pair (hi.pair hb))

theorem ptests {n i : α → ℕ} (hn : Primrec n) (hi : Primrec i) :
    Primrec fun a => (List.range 2).flatMap fun b => side (i a) b ++ checks (n a) (i a) b :=
  Prim.flatMap (Primrec.const _) (Prim.append (pside (hi.comp Primrec.fst) Primrec.snd)
    (pchecks (hn.comp Primrec.fst) (hi.comp Primrec.fst) Primrec.snd))

theorem pvertices {n : α → ℕ} {p : α → MatrixCode} (hn : Primrec n) (hp : Primrec p) :
    Primrec fun a => (List.range (p a).1).flatMap fun i => link (p a) i ++
      (List.range 2).flatMap fun b => side i b ++ checks (n a) i b :=
  Prim.flatMap (Prim.range (Prim.first hp)) (Prim.append
    (plink (hp.comp Primrec.fst) Primrec.snd) (ptests (hn.comp Primrec.fst) Primrec.snd))

theorem pasks {n : α → ℕ} {p : α → MatrixCode} (hn : Primrec n) (hp : Primrec p) :
    Primrec fun a => asks (n a) (p a) := by
  have h : Primrec fun a => (cells (n a) (p a).1).map fun x => ((x,[]) : Ask) :=
    Prim.map (pcells hn (Prim.first hp)) (Primrec.pair Primrec.snd (Primrec.const []))
  unfold asks
  exact Prim.append h (pvertices hn hp)

theorem ptable {n : α → ℕ} {p : α → MatrixCode} (hn : Primrec n) (hp : Primrec p) :
    Primrec fun a => table (n a) (p a) := by
  unfold table
  exact Listed.table_primitive (pcells hn (Prim.first hp)) (pasks hn hp)
end

/-! Names of the wires. -/

variable {I : Type} {n m : ℕ}

def sort : Check → ℕ
  | .left => 0
  | .right => 1
  | .link => 2
  | .joint => 3

def spot : Option (Fin n) → ℕ
  | none => 0
  | some j => j.val+1

def name : Port n → ℕ × ℕ
  | .payload => (1,0)
  | .mate => (2,0)
  | .first => (3,0)
  | .second => (4,0)
  | .diagonal => (5,0)
  | .copy => (6,0)
  | .test c j => (7+sort c,spot j)

lemma sort_inj : Function.Injective sort := by
  rintro (_|_) (_|_) h <;> simp_all [sort]

lemma sort_lt (c : Check) : sort c < 4 := by cases c <;> decide

lemma sort_onto {c : ℕ} (h : c < 4) : ∃ d, sort d = c := by
  interval_cases c
  exacts [⟨.left,rfl⟩,⟨.right,rfl⟩,⟨.link,rfl⟩,⟨.joint,rfl⟩]

lemma spot_inj : Function.Injective (spot (n:=n)) := by
  rintro (_|a) (_|b) h <;> simp_all [spot,Fin.val_inj]

lemma spot_lt (j : Option (Fin n)) : spot j < n+1 := by
  rcases j with _|j <;> simp [spot]

lemma spot_onto {j : ℕ} (h : j < n+1) : ∃ k : Option (Fin n), spot k = j := by
  cases j with
  | zero => exact ⟨none,rfl⟩
  | succ j => exact ⟨some ⟨j,by omega⟩,rfl⟩

lemma name_inj : Function.Injective (name (n:=n)) := by
  intro a b h
  cases a <;> cases b <;> simp [name] at h ⊢ <;> first | omega | skip
  exact ⟨sort_inj h.1,spot_inj h.2⟩

lemma name_pos (a : Port n) : 0 < (name a).1 := by cases a <;> simp [name]

lemma in_ports (x : ℕ × ℕ) : x ∈ ports n ↔ ∃ a : Port n, name a = x := by
  simp only [ports,List.mem_append,List.mem_map,List.mem_range,List.mem_flatMap]
  constructor
  · rintro (⟨k,hk,rfl⟩|⟨c,hc,j,hj,rfl⟩)
    · interval_cases k
      exacts [⟨.payload,rfl⟩,⟨.mate,rfl⟩,⟨.first,rfl⟩,⟨.second,rfl⟩,⟨.diagonal,rfl⟩,⟨.copy,rfl⟩]
    obtain ⟨d,rfl⟩ := sort_onto hc
    obtain ⟨k,rfl⟩ := spot_onto hj
    exact ⟨.test d k,rfl⟩
  rintro ⟨a,rfl⟩
  cases a with
  | test c j => exact .inr ⟨_,sort_lt c,_,spot_lt j,rfl⟩
  | payload => exact .inl ⟨0,by decide,rfl⟩
  | mate => exact .inl ⟨1,by decide,rfl⟩
  | first => exact .inl ⟨2,by decide,rfl⟩
  | second => exact .inl ⟨3,by decide,rfl⟩
  | diagonal => exact .inl ⟨4,by decide,rfl⟩
  | copy => exact .inl ⟨5,by decide,rfl⟩

variable (e : I ≃ Fin m)

def token : Wire I n → Token
  | none => (0,0,0,0)
  | some ((i,b),a) => ((e i).val,b.toNat,name a)

lemma token_inj : Function.Injective (token (n:=n) e) := by
  rintro (_|⟨⟨i,b⟩,a⟩) (_|⟨⟨j,c⟩,d⟩) h
  · rfl
  · have h' := congrArg (fun t : Token => t.2.2.1) h
    exact absurd h' (name_pos d).ne
  · have h' := congrArg (fun t : Token => t.2.2.1) h
    exact absurd h' (name_pos a).ne'
  have h₁ := (Prod.mk.inj h).1
  have h₂ := Prod.mk.inj (Prod.mk.inj h).2
  have hb : b = c := by cases b <;> cases c <;> simp_all
  rw [e.injective (Fin.ext h₁),hb,name_inj h₂.2]

lemma side_onto {b : ℕ} (h : b < 2) : ∃ c : Bool, c.toNat = b := by
  interval_cases b
  exacts [⟨false,rfl⟩,⟨true,rfl⟩]

lemma cover (x : Token) : x ∈ cells n m ↔ ∃ i : Wire I n, token e i = x := by
  simp only [cells,List.mem_cons,List.mem_flatMap,List.mem_range,List.mem_map,in_ports]
  constructor
  · rintro (rfl|⟨i,hi,b,hb,_,⟨a,rfl⟩,rfl⟩)
    · exact ⟨none,rfl⟩
    obtain ⟨c,rfl⟩ := side_onto hb
    exact ⟨some ((e.symm ⟨i,hi⟩,c),a),by simp [token]⟩
  rintro ⟨_|⟨⟨i,b⟩,a⟩,rfl⟩
  · exact .inl rfl
  exact .inr ⟨_,(e i).isLt,_,Bool.toNat_lt b,_,⟨a,rfl⟩,rfl⟩

/-! Membership in the listed missing sets. -/

variable (i : I) (b : Bool) (y : Wire I n)

lemma is_anchor : token e y = (0,0,0,0) ↔ y = none := (token_inj e).eq_iff' rfl
lemma is_wire (a : Port n) : token e y = ((e i).val,b.toNat,name a) ↔ y = w (i,b) a :=
  (token_inj e).eq_iff' rfl
lemma is_payload : token e y = ((e i).val,b.toNat,1,0) ↔ y = w (i,b) .payload :=
  (token_inj e).eq_iff' rfl
lemma is_mate : token e y = ((e i).val,b.toNat,2,0) ↔ y = w (i,b) .mate :=
  (token_inj e).eq_iff' rfl
lemma is_first : token e y = ((e i).val,b.toNat,3,0) ↔ y = w (i,b) .first :=
  (token_inj e).eq_iff' rfl
lemma is_second : token e y = ((e i).val,b.toNat,4,0) ↔ y = w (i,b) .second :=
  (token_inj e).eq_iff' rfl
lemma is_diagonal : token e y = ((e i).val,b.toNat,5,0) ↔ y = w (i,b) .diagonal :=
  (token_inj e).eq_iff' rfl
lemma is_copy : token e y = ((e i).val,b.toNat,6,0) ↔ y = w (i,b) .copy :=
  (token_inj e).eq_iff' rfl

lemma in_veil (c : Check) :
    token e y ∈ veil (e i) b.toNat (sort c) ↔ y ∈ hide (i,b) c := by
  cases c <;> simp [veil,sort,hide,is_anchor,is_payload,is_mate,is_first,is_second,
    is_diagonal,is_copy]

lemma in_others (c : Check) (j : Option (Fin n)) :
    token e y ∈ others n (e i) b.toNat (sort c) (spot j) ↔
      ∃ k, k ≠ j ∧ testAt (i,b) c k = y := by
  simp only [others,List.mem_map,List.mem_filter,List.mem_range,decide_eq_true_eq]
  constructor
  · rintro ⟨k,⟨hk,hn⟩,h⟩
    obtain ⟨k,rfl⟩ := spot_onto hk
    exact ⟨k,fun he => hn (congrArg spot he),((is_wire e i b y (.test c k)).mp h.symm).symm⟩
  rintro ⟨k,hk,rfl⟩
  exact ⟨spot k,⟨spot_lt k,fun h => hk (spot_inj h)⟩,rfl⟩

lemma in_check (c : Check) (j : Option (Fin n)) :
    token e y ∈ veil (e i) b.toNat (sort c) ++ others n (e i) b.toNat (sort c) (spot j) ↔
      y ∈ (hide (i,b) c ∪ Set.range (testAt (i,b) c)) \ {testAt (i,b) c j} := by
  rw [List.mem_append,in_veil,in_others]
  simp only [Set.mem_sdiff,Set.mem_union,Set.mem_range,Set.mem_singleton_iff]
  constructor
  · rintro (h|⟨k,hk,rfl⟩)
    · exact ⟨.inl h,fun he => fresh (i,b) c j (he ▸ h)⟩
    exact ⟨.inr ⟨k,rfl⟩,fun he => hk (test_inj _ _ he)⟩
  rintro ⟨h|⟨k,rfl⟩,hn⟩
  · exact .inl h
  exact .inr ⟨k,fun he => hn (congrArg _ he),rfl⟩

/-! Each listed request is a request of the board, and conversely. -/

variable {G : Graph} (g : G.D ≃ Fin m)

def Fits (x : Wire G.D n) (J : Set (Wire G.D n)) (z : Ask) : Prop :=
  z.1 = token g x ∧ ∀ y, token g y ∈ z.2 ↔ y ∈ J

lemma fits_unique {x x' : Wire G.D n} {J J' : Set (Wire G.D n)} {z : Ask}
    (h : Fits g x J z) (h' : Fits g x' J' z) : x = x' ∧ J = J' :=
  ⟨token_inj g (h.1.symm.trans h'.1),Set.ext fun y => (h.2 y).symm.trans (h'.2 y)⟩

lemma fits_simulate (i : G.D) :
    Fits (n:=n) g (dst i) (old '' G.miss i)
      (((g i).val,0,2,0),(Weave.row (matrix G g) (g i)).map fun j => (j,0,1,0)) := by
  refine ⟨rfl,fun y => ?_⟩
  simp only [List.mem_map,Weave.in_row,Set.mem_image]
  constructor
  · rintro ⟨_,⟨j,hj,rfl⟩,h⟩
    exact ⟨j,hj,((is_payload g j false y).mp h.symm).symm⟩
  rintro ⟨j,hj,rfl⟩
  exact ⟨_,⟨j,hj,rfl⟩,rfl⟩

lemma forward {z : Ask} (hz : z ∈ asks n (matrix G g)) :
    ∃ x J, Fits g x J z ∧ Want (single G.miss) n x J := by
  simp only [asks,List.mem_append,List.mem_map,List.mem_flatMap,List.mem_range] at hz
  rcases hz with ⟨t,ht,rfl⟩|⟨i,hi,hz⟩
  · obtain ⟨x,rfl⟩ := (cover g t).mp ht
    exact ⟨x,∅,⟨rfl,by simp⟩,.single x⟩
  have hi' : i < m := hi
  obtain ⟨i,rfl⟩ : ∃ a, (g a).val = i := ⟨g.symm ⟨i,hi'⟩,by simp⟩
  rcases hz with hz|⟨b,hb,hz⟩
  · simp only [link,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl
    · refine ⟨old i,{w (i,true) .payload},⟨rfl,fun y => ?_⟩,.separate i⟩
      simpa using is_payload g i true y
    exact ⟨_,_,fits_simulate g i,.simulate i _ (G.loop i) rfl⟩
  obtain ⟨b,rfl⟩ := side_onto hb
  rcases hz with hz|hz
  · simp only [side,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl
    · exact ⟨_,_,⟨rfl,fun y => by simp [is_anchor]⟩,.first (i,b)⟩
    · exact ⟨_,_,⟨rfl,fun y => by simp [is_anchor,is_first]⟩,.second (i,b)⟩
    · exact ⟨_,_,⟨rfl,fun y => by simp [is_anchor,is_first]⟩,.dl (i,b)⟩
    exact ⟨_,_,⟨rfl,fun y => by simp [is_anchor,is_second]⟩,.dr (i,b)⟩
  simp only [checks,List.mem_flatMap,List.mem_range,List.mem_map] at hz
  obtain ⟨c,hc,j,hj,rfl⟩ := hz
  obtain ⟨c,rfl⟩ := sort_onto hc
  obtain ⟨j,rfl⟩ := spot_onto hj
  exact ⟨testAt (i,b) c j,_,⟨rfl,fun y => in_check g i b y c j⟩,.check (i,b) c j⟩

lemma backward {x : Wire G.D n} {J : Set (Wire G.D n)} (h : Want (single G.miss) n x J) :
    ∃ z ∈ asks n (matrix G g), Fits g x J z := by
  have local_ask (i : G.D) (z : Ask) (hz : z ∈ link (matrix G g) (g i) ∨
      ∃ b : Bool, z ∈ side (g i) b.toNat ∨ z ∈ checks n (g i) b.toNat) :
      z ∈ asks n (matrix G g) := by
    simp only [asks,List.mem_append,List.mem_flatMap,List.mem_range]
    refine .inr ⟨_,(g i).isLt,hz.imp_right ?_⟩
    rintro ⟨b,hb⟩
    exact ⟨_,Bool.toNat_lt b,hb⟩
  cases h with
  | single x =>
    refine ⟨(token g x,[]),?_,rfl,by simp⟩
    simp only [asks,List.mem_append,List.mem_map]
    exact .inl ⟨_,(cover g _).mpr ⟨x,rfl⟩,rfl⟩
  | first l => exact ⟨_,local_ask l.1 _ (.inr ⟨l.2,.inl (List.mem_cons_self ..)⟩),rfl,
      fun y => by simp [is_anchor]⟩
  | second l => exact ⟨_,local_ask l.1 _ (.inr ⟨l.2,.inl (.tail _ (List.mem_cons_self ..))⟩),rfl,
      fun y => by simp [is_anchor,is_first]⟩
  | dl l => exact ⟨_,local_ask l.1 _ (.inr ⟨l.2,.inl (.tail _ (.tail _ (List.mem_cons_self ..)))⟩),
      rfl,fun y => by simp [is_anchor,is_first]⟩
  | dr l => exact ⟨_,local_ask l.1 _ (.inr ⟨l.2,.inl (.tail _ (.tail _ (.tail _
      (List.mem_cons_self ..))))⟩),rfl,fun y => by simp [is_anchor,is_second]⟩
  | separate i =>
    refine ⟨_,local_ask i _ (.inl (List.mem_cons_self ..)),rfl,fun y => ?_⟩
    simpa using is_payload g i true y
  | check l c j =>
    obtain ⟨i,b⟩ := l
    refine ⟨(((g i).val,b.toNat,7+sort c,spot j),_),local_ask i _ (.inr ⟨b,.inr ?_⟩),rfl,
      fun y => in_check g i b y c j⟩
    simp only [checks,List.mem_flatMap,List.mem_range,List.mem_map]
    exact ⟨_,sort_lt c,_,spot_lt j,rfl⟩
  | simulate i J _ hg =>
    obtain rfl : J = G.miss i := hg
    exact ⟨_,local_ask i _ (.inl (.tail _ (List.mem_cons_self ..))),fits_simulate g i⟩

theorem table_ok {p : MatrixCode} (h : Padding.numbered G p) (n : ℕ) :
    Bundle.represents ⟨Wire G.D n,Want (single G.miss) n,proper _ _⟩ (table n p) := by
  obtain ⟨m,g,rfl⟩ := h
  refine Listed.represents (A:=⟨Wire G.D n,Want (single G.miss) n,proper _ _⟩)
    (token g) (token_inj g) (cover g) ?_
  intro x J
  constructor
  · rintro ⟨z,hz,hf⟩
    obtain ⟨x',J',hf',hw⟩ := forward g hz
    obtain ⟨rfl,rfl⟩ := fits_unique g hf hf'
    exact ⟨Fold.no_self hw,hw⟩
  rintro ⟨_,hw⟩
  exact backward g hw

/-! The whole integral reduction, with the threshold as an input. -/

def half (n : ℕ) (c : Bundle.Spec) : Bundle.Spec := table n (Bundle.output (2*n+3) c)

theorem phalf {α : Type} [Primcodable α] {n : α → ℕ} {c : α → Bundle.Spec}
    (hn : Primrec n) (hc : Primrec c) : Primrec fun a => half (n a) (c a) := by
  unfold half
  exact ptable hn (Bundle.primitive.comp
    (Prim.add (Prim.mul (Primrec.const 2) hn) (Primrec.const 3)) hc)

theorem half_ok {A : Board} {c : Bundle.Spec} (h : Bundle.represents A c) (n : ℕ) :
    Bundle.represents (A.doubleAt n) (half n c) :=
  table_ok (Bundle.correct h (2*n+3)) n

def drop (t : ℕ × Bundle.Spec) : ℕ × Bundle.Spec :=
  if t.1 = 0 then t else (t.1/2,half (t.1/2) (Bundle.padded (1-t.1%2) t.2))

theorem drop_primitive : Primrec drop := by
  unfold drop
  refine Prim.ite (by prim) Primrec.id (Primrec.pair (by prim) (phalf (by prim) ?_))
  exact Bundle.primitive_padded.comp (by prim) Primrec.snd

def lower (a : ℕ) (c : Bundle.Spec) : Bundle.Spec := (drop^[a] (a,c)).2

theorem lower_primitive : Primrec₂ lower := by
  have h : Primrec fun t : ℕ × Bundle.Spec => drop^[t.1] t :=
    Prim.iter Primrec.fst Primrec.id (drop_primitive.comp Primrec.snd)
  exact Prim.second h

theorem lower_ok {A : Board} {c : Bundle.Spec} (h : Bundle.represents A c) (a : ℕ) :
    Bundle.represents (A.reduce a) (lower a c) := by
  suffices H : ∀ k, a ≤ k → Bundle.represents (A.reduce a) (drop^[k] (a,c)).2 from H a le_rfl
  induction a using Nat.strong_induction_on generalizing A c with
  | h a ih =>
    intro k hk
    rw [Board.reduce]
    split
    · rename_i ha
      rw [Function.iterate_fixed (by simp [drop,ha])]
      exact h
    rename_i ha
    obtain ⟨k,rfl⟩ : ∃ l, k = l+1 := ⟨k-1,by omega⟩
    rw [Function.iterate_succ_apply]
    have hd : drop (a,c) = (a/2,half (a/2) (Bundle.padded (1-a%2) c)) := by simp [drop,ha]
    rw [hd]
    exact ih (a/2) (by omega) (half_ok (Bundle.padded_ok h _) _) k (by omega)

end
end RateCut.Cert.Halve
