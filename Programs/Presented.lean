import Programs.Listing
import Programs.Conjugates
import Programs.Separate

/-! The word instances of a finitely presented group. A fixed finite part of the group is listed
    once and for all. Each word adds one label for each prefix, with a formal inverse. -/

namespace RateCut.Force
open Finset Source Cert.DiagramCode
open scoped Classical
noncomputable section

variable {n : ℕ} {rels : Set (FreeGroup (Fin n))}

lemma value_nil : value rels [] = 1 := map_one (PresentedGroup.mk rels)

lemma value_append (u v : Word n) : value rels (u ++ v) = value rels u * value rels v := by
  unfold value
  rw [← FreeGroup.mul_mk,map_mul]

lemma take_next {r : Word n} {j : ℕ} (h : j < r.length) : r.take (j+1) = r.take j ++ [r[j]] :=
  (List.take_append_getElem h).symm

/-- A finite part of the group, containing the letters, the prefixes of relators and inverses. -/
structure Core (rels : Set (FreeGroup (Fin n))) where
  N : ℕ
  pos : 0 < N
  f : Fin N → PresentedGroup rels
  gen : Fin n × Bool → Fin N
  unit : f ⟨0,pos⟩ = 1
  letter : ∀ x, f (gen x) = value rels [x]
  inv : ∀ x, ∃ y, f x * f y = 1
  prefixes : ∀ r ∈ rels, ∀ j ≤ r.toWord.length, ∃ x, f x = value rels (r.toWord.take j)

theorem exists_core (hf : rels.Finite) : Nonempty (Core rels) := by
  let A : Set (PresentedGroup rels) := (Set.range fun x : Fin n × Bool => value rels [x]) ∪
    ⋃ r ∈ rels, (fun j => value rels (r.toWord.take j)) '' (Set.Iic r.toWord.length)
  have hA : A.Finite := (Set.finite_range _).union
    (hf.biUnion fun r _ => (Set.finite_Iic _).image _)
  let l : List (PresentedGroup rels) := 1 :: (hA.toFinset.toList ++ hA.toFinset.toList.map (·⁻¹))
  have mem {x} (hx : x ∈ A) : ∃ i, l.get i = x :=
    List.mem_iff_get.mp (by simp [l,hx])
  have hg (x : Fin n × Bool) : ∃ i, l.get i = value rels [x] := mem (.inl ⟨x,rfl⟩)
  choose gen hgen using hg
  refine ⟨⟨l.length,by simp [l],l.get,gen,rfl,hgen,?_,?_⟩⟩
  · intro x
    have hx : l.get x ∈ l := List.get_mem _ _
    have hy : (l.get x)⁻¹ ∈ l := by
      simp only [l,List.mem_cons,List.mem_append,mem_toList,Set.Finite.mem_toFinset,
        List.mem_map] at hx ⊢
      rcases hx with hx|hx|⟨y,hy,hx⟩
      · exact .inl (by rw [hx,inv_one])
      · exact .inr (.inr ⟨_,hx,rfl⟩)
      exact .inr (.inl (by rw [← hx,inv_inv]; exact hy))
    obtain ⟨y,hy⟩ := List.mem_iff_get.mp hy
    exact ⟨y,by rw [hy,mul_inv_cancel]⟩
  intro r hr j hj
  exact mem (.inr (Set.mem_biUnion hr ⟨j,hj,rfl⟩))

/-- A sequence that multiplies by the letters of a word is the sequence of its prefixes. -/
lemma chain {M : Type} [Group M] (φ : FreeGroup (Fin n) →* M) (r : Word n) (a : ℕ → M)
    (zero : a 0 = 1) (step : ∀ j (h : j < r.length), a (j+1) = a j * φ (FreeGroup.mk [r[j]])) :
    ∀ j ≤ r.length, a j = φ (FreeGroup.mk (r.take j)) := by
  intro j
  induction j with
  | zero => exact fun _ => zero.trans (map_one φ).symm
  | succ j ih =>
    intro hj
    rw [step j hj,ih (by omega),take_next hj,← FreeGroup.mul_mk,map_mul]

namespace Core
variable (K : Core rels) (w : Word n)

/-- The true products of the finite part. -/
def base : List (ℕ × ℕ × ℕ) :=
  ((univ : Finset (Fin K.N × Fin K.N × Fin K.N)).filter fun t =>
    K.f t.1 * K.f t.2.1 = K.f t.2.2).toList.map fun t => (t.1.val,t.2.1.val,t.2.2.val)

/-- The number of labels for a word. -/
def size : ℕ := K.N + 2*(w.length+1)

/-- All listed products for a word. -/
def triples : List (ℕ × ℕ × ℕ) :=
  K.base ++ ((K.N,0,0) :: ((List.range (K.size w)).flatMap (fun v => [(0,v,v),(v,0,v)]) ++
    ((List.range (w.length+1)).flatMap
      (fun j => [(K.N+2*j,K.N+2*j+1,0),(K.N+2*j+1,K.N+2*j,0)]) ++
    (List.range w.length).map
      (fun j => (K.N+2*j,(w.map fun x => (K.gen x).val).getD j 0,K.N+2*j+2)))))

def code : Code := ((K.size w,K.N+2*w.length),K.triples w)

theorem code_primitive : Primrec K.code := by
  open Primrec in
  have len : Primrec fun w : Word n => w.length := list_length
  have twice {α : Type} [Primcodable α] {f : α → ℕ} (hf : Primrec f) :
      Primrec fun a => K.N + 2*f a := nat_add.comp (const _) (nat_mul.comp (const 2) hf)
  have size : Primrec K.size := twice (succ.comp len)
  have units : Primrec₂ fun (_ : Word n) (v : ℕ) => [((0:ℕ),v,v),(v,(0:ℕ),v)] :=
    list_cons.comp ((const 0).pair (snd.pair snd))
      (list_cons.comp (snd.pair ((const 0).pair snd)) (const []))
  have x : Primrec fun p : Word n × ℕ => K.N + 2*p.2 := twice snd
  have invs : Primrec₂ fun (_ : Word n) (j : ℕ) =>
      [(K.N+2*j,K.N+2*j+1,(0:ℕ)),(K.N+2*j+1,K.N+2*j,(0:ℕ))] :=
    list_cons.comp (x.pair ((succ.comp x).pair (const 0)))
      (list_cons.comp ((succ.comp x).pair (x.pair (const 0))) (const []))
  have letters : Primrec fun w : Word n => w.map fun x => (K.gen x).val :=
    list_map Primrec.id ((dom_finite fun x => (K.gen x).val).comp snd)
  have steps : Primrec₂ fun (w : Word n) (j : ℕ) =>
      (K.N+2*j,(w.map fun x => (K.gen x).val).getD j 0,K.N+2*j+2) :=
    x.pair (((list_getD 0).comp (letters.comp fst) snd).pair (succ.comp (succ.comp x)))
  exact (size.pair (twice len)).pair (list_append.comp (const _) (list_cons.comp (const _)
    (list_append.comp (list_flatMap (list_range.comp size) units)
      (list_append.comp (list_flatMap (list_range.comp (succ.comp len)) invs)
        (list_map (list_range.comp len) steps)))))

lemma mem_base (x y z : ℕ) : (x,y,z) ∈ K.base ↔ ∃ a b c : Fin K.N, K.f a * K.f b = K.f c ∧
    a.val = x ∧ b.val = y ∧ c.val = z := by
  simp [base]

lemma mem_triples (x y z : ℕ) : (x,y,z) ∈ K.triples w ↔
    (∃ a b c : Fin K.N, K.f a * K.f b = K.f c ∧ a.val = x ∧ b.val = y ∧ c.val = z) ∨
    (x = K.N ∧ y = 0 ∧ z = 0) ∨
    (∃ v < K.size w, (x = 0 ∧ y = v ∧ z = v) ∨ (x = v ∧ y = 0 ∧ z = v)) ∨
    (∃ j < w.length+1, (x = K.N+2*j ∧ y = K.N+2*j+1 ∧ z = 0) ∨
      (x = K.N+2*j+1 ∧ y = K.N+2*j ∧ z = 0)) ∨
    ∃ j, ∃ h : j < w.length, x = K.N+2*j ∧ y = (K.gen w[j]).val ∧ z = K.N+2*j+2 := by
  unfold triples
  rw [List.mem_append,mem_base,List.mem_cons,List.mem_append,List.mem_append]
  refine or_congr Iff.rfl (or_congr (by simp) (or_congr ?_ (or_congr ?_ ?_)))
  · simp only [List.mem_flatMap,List.mem_range,List.mem_cons,List.not_mem_nil,or_false,
      Prod.mk.injEq]
  · simp only [List.mem_flatMap,List.mem_range,List.mem_cons,List.not_mem_nil,or_false,
      Prod.mk.injEq]
  simp only [List.mem_map,List.mem_range,Prod.mk.injEq]
  constructor
  · rintro ⟨j,hj,h1,h2,h3⟩
    exact ⟨j,hj,h1.symm,by rw [← h2]; simp [hj],h3.symm⟩
  rintro ⟨j,hj,h1,h2,h3⟩
  exact ⟨j,hj,h1.symm,by rw [h2]; simp [hj],h3.symm⟩

lemma triples_small {x y z : ℕ} (h : (x,y,z) ∈ K.triples w) :
    x < K.size w ∧ y < K.size w ∧ z < K.size w := by
  have p := K.pos
  rw [mem_triples] at h
  unfold size at *
  rcases h with ⟨a,b,c,-,rfl,rfl,rfl⟩|h|⟨v,h⟩|⟨j,h⟩|⟨j,hj,rfl,rfl,rfl⟩
  · have := a.isLt
    have := b.isLt
    have := c.isLt
    omega
  · omega
  · omega
  · omega
  have := (K.gen w[j]).isLt
  omega

/-- The multiplication table of a word. -/
def table : Table (Fin (K.code w).1.1) where
  e := ⟨0,by have := K.pos; change 0 < K.N + _; omega⟩
  R x y z := (x.val,y.val,z.val) ∈ K.triples w
  left x := (K.mem_triples w _ _ _).mpr (.inr (.inr (.inl ⟨x.val,x.isLt,.inl ⟨rfl,rfl,rfl⟩⟩)))
  right x := (K.mem_triples w _ _ _).mpr (.inr (.inr (.inl ⟨x.val,x.isLt,.inr ⟨rfl,rfl,rfl⟩⟩)))
  inv x := by
    have hx : x.val < K.N + 2*(w.length+1) := x.isLt
    have small {y : ℕ} (hy : y < K.N + 2*(w.length+1)) : y < (K.code w).1.1 := hy
    by_cases h : x.val < K.N
    · obtain ⟨y,hy⟩ := K.inv ⟨x,h⟩
      have hy' := mul_eq_one_comm.mp hy
      have hs : y.val < (K.code w).1.1 := small (by omega)
      refine ⟨⟨y.val,hs⟩,(K.mem_triples w _ _ _).mpr (.inl ⟨⟨x,h⟩,y,⟨0,K.pos⟩,?_,rfl,rfl,rfl⟩),
        (K.mem_triples w _ _ _).mpr (.inl ⟨y,⟨x,h⟩,⟨0,K.pos⟩,?_,rfl,rfl,rfl⟩)⟩
      · rw [hy,K.unit]
      rw [hy',K.unit]
    obtain ⟨j,hj⟩ : ∃ j, x.val = K.N+2*j ∨ x.val = K.N+2*j+1 := ⟨(x.val-K.N)/2,by omega⟩
    have hjl : j < w.length+1 := by omega
    rcases hj with hj|hj
    · exact ⟨⟨K.N+2*j+1,small (by omega)⟩,
        (K.mem_triples w _ _ _).mpr (.inr (.inr (.inr (.inl ⟨j,hjl,.inl ⟨hj,rfl,rfl⟩⟩)))),
        (K.mem_triples w _ _ _).mpr (.inr (.inr (.inr (.inl ⟨j,hjl,.inr ⟨rfl,hj,rfl⟩⟩))))⟩
    exact ⟨⟨K.N+2*j,small (by omega)⟩,
      (K.mem_triples w _ _ _).mpr (.inr (.inr (.inr (.inl ⟨j,hjl,.inr ⟨hj,rfl,rfl⟩⟩)))),
      (K.mem_triples w _ _ _).mpr (.inr (.inr (.inr (.inl ⟨j,hjl,.inl ⟨rfl,hj,rfl⟩⟩))))⟩

lemma lists : Lists (K.code w) (K.table w) where
  unit := rfl
  sound := by
    rintro ⟨x,y,z⟩ h
    obtain ⟨hx,hy,hz⟩ := K.triples_small w h
    exact ⟨⟨x,hx⟩,⟨y,hy⟩,⟨z,hz⟩,h,rfl⟩
  complete _ _ _ h := h

/-- The label of the whole word. -/
def last : Fin (K.code w).1.1 := ⟨K.N+2*w.length,by change _ < K.N + _; omega⟩

lemma last_ne : K.last w ≠ (K.table w).e := by
  intro h
  have h : K.N+2*w.length = 0 := congrArg Fin.val h
  have := K.pos
  omega

/-- The group elements of the labels. -/
def element (x : ℕ) : PresentedGroup rels :=
  if h : x < K.N then K.f ⟨x,h⟩ else
    if (x-K.N)%2 = 0 then value rels (w.take ((x-K.N)/2))
    else (value rels (w.take ((x-K.N)/2)))⁻¹

lemma element_core (x : Fin K.N) : K.element w x.val = K.f x := dite_eq_left x.isLt

lemma element_zero : K.element w 0 = 1 := (K.element_core w ⟨0,K.pos⟩).trans K.unit

lemma element_even (j : ℕ) : K.element w (K.N+2*j) = value rels (w.take j) := by
  unfold element
  rw [dite_eq_right (by omega),ite_eq_left (by omega)]
  congr
  omega

lemma element_odd (j : ℕ) : K.element w (K.N+2*j+1) = (value rels (w.take j))⁻¹ := by
  unfold element
  rw [dite_eq_right (by omega),ite_eq_right (by omega)]
  congr
  omega

lemma element_mul {x y z : ℕ} (h : (x,y,z) ∈ K.triples w) :
    K.element w x * K.element w y = K.element w z := by
  rw [mem_triples] at h
  rcases h with ⟨a,b,c,h,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨v,-,⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩⟩|
    ⟨j,-,⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩⟩|⟨j,hj,rfl,rfl,rfl⟩
  · simpa only [element_core] using h
  · have e := K.element_even w 0
    rw [mul_zero,add_zero,List.take_zero,value_nil] at e
    rw [e,element_zero,one_mul]
  · rw [element_zero,one_mul]
  · rw [element_zero,mul_one]
  · rw [element_even,element_odd,element_zero,mul_inv_cancel]
  · rw [element_even,element_odd,element_zero,inv_mul_cancel]
  rw [element_even,element_core,K.letter,show K.N+2*j+2 = K.N+2*(j+1) by omega,element_even,
    take_next hj,value_append]

/-- The instance of a word. -/
def problem : Instance (PresentedGroup rels) :=
  letI : Fintype (Products (K.table w)) := Fintype.ofFinite _
  { L := Fin (K.code w).1.1
    P := Fin (K.code w).1.1 × Fin 12
    Q := Products (K.table w) × Pair
    D := chart (K.table w) (K.last w) (K.last_ne w)
    l := fun x => K.element w x.val
    holds := chart_realizes _ _ _ _ (K.element_zero w) fun _ _ _ h => K.element_mul w h }

lemma problem_word : (K.problem w).word = value rels w := by
  change K.element w (K.N+2*w.length) = _
  rw [element_even,List.take_length]

lemma problem_presents : Presents (data (K.code w)) (K.problem w).D :=
  presents (K.lists w) (K.last w) rfl (K.last_ne w)

/-- Relators hold in each action of the table, so a trivial word acts trivially. -/
theorem last_trivial (h : value rels w = 1) : (K.table w).Trivial (K.last w) := by
  intro S π resp
  have hs {x : ℕ} (hx : x < K.N) : x < (K.code w).1.1 := by
    change x < K.N + _
    omega
  let c (x : Fin K.N) : Equiv.Perm S := π ⟨x.val,hs x.isLt⟩
  have mul {x y z : Fin K.N} (e : K.f x * K.f y = K.f z) : c x * c y = c z :=
    resp.mul _ _ _ ((K.mem_triples w _ _ _).mpr (.inl ⟨x,y,z,e,rfl,rfl,rfl⟩))
  have zero : c ⟨0,K.pos⟩ = 1 := resp.unit
  have one {x : Fin K.N} (e : K.f x = 1) : c x = 1 := by
    have := mul (x:=x) (y:=⟨0,K.pos⟩) (z:=⟨0,K.pos⟩) (by rw [e,one_mul])
    rwa [zero,mul_one] at this
  let φ : FreeGroup (Fin n) →* Equiv.Perm S := FreeGroup.lift fun i => c (K.gen (i,true))
  have letter (x : Fin n × Bool) : φ (FreeGroup.mk [x]) = c (K.gen x) := by
    obtain ⟨i,b⟩ := x
    cases b
    · have e : c (K.gen (i,true)) * c (K.gen (i,false)) = 1 := by
        rw [← zero]
        apply mul
        rw [K.letter,K.letter,K.unit,← value_append]
        unfold value
        rw [show FreeGroup.mk ([(i,true)] ++ [(i,false)]) = 1 from by
          rw [← FreeGroup.mul_mk]
          exact mul_inv_cancel (FreeGroup.of i),map_one]
      simp only [φ,FreeGroup.lift_mk,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
        mul_one,Bool.cond_false]
      exact inv_eq_of_mul_eq_one_right e
    simp [φ,FreeGroup.lift_mk]
  have rel : ∀ r ∈ rels, FreeGroup.lift (fun i => c (K.gen (i,true))) r = 1 := by
    intro r hr
    change φ r = 1
    let a (j : ℕ) : Equiv.Perm S :=
      if h : ∃ x, K.f x = value rels (r.toWord.take j) then c h.choose else 1
    have ha {j : ℕ} (hj : j ≤ r.toWord.length) :
        ∃ x, K.f x = value rels (r.toWord.take j) ∧ a j = c x := by
      have h := K.prefixes r hr j hj
      exact ⟨h.choose,h.choose_spec,dite_eq_left h⟩
    have ch := chain φ r.toWord a (by
      obtain ⟨x,hx,e⟩ := ha (Nat.zero_le _)
      rw [e]
      exact one (hx.trans (by rw [List.take_zero,value_nil]))) (by
      intro j hj
      obtain ⟨x,hx,ex⟩ := ha hj.le
      obtain ⟨y,hy,ey⟩ := ha (show j+1 ≤ _ from hj)
      rw [ex,ey,letter]
      refine (mul ?_).symm
      rw [hx,hy,K.letter,take_next hj,value_append]) _ le_rfl
    obtain ⟨x,hx,e⟩ := ha (le_refl r.toWord.length)
    rw [List.take_length,FreeGroup.mk_toWord] at ch
    rw [← ch,e]
    apply one
    rw [hx,List.take_length]
    unfold value
    rw [FreeGroup.mk_toWord]
    exact PresentedGroup.one_of_mem hr
  have hj {j : ℕ} (h : j ≤ w.length) : K.N+2*j < (K.code w).1.1 := by
    change _ < K.N + _
    omega
  let a (j : ℕ) : Equiv.Perm S := if h : j ≤ w.length then π ⟨K.N+2*j,hj h⟩ else 1
  have ch := chain φ w a (by
    have e := resp.mul ⟨K.N,hj (Nat.zero_le _)⟩ (K.table w).e (K.table w).e
      ((K.mem_triples w _ _ _).mpr (.inr (.inl ⟨rfl,rfl,rfl⟩)))
    rw [resp.unit,mul_one] at e
    exact (dite_eq_left (Nat.zero_le _)).trans e) (by
    intro j h
    have e := resp.mul ⟨K.N+2*j,hj h.le⟩ ⟨(K.gen w[j]).val,hs (K.gen w[j]).isLt⟩
      ⟨K.N+2*(j+1),hj h⟩
      ((K.mem_triples w _ _ _).mpr (.inr (.inr (.inr (.inr ⟨j,h,rfl,rfl,rfl⟩)))))
    rw [letter]
    refine (dite_eq_left (show j+1 ≤ w.length from h)).trans (e.symm.trans ?_)
    exact congrArg (· * c (K.gen w[j])) (dite_eq_left h.le : a j = _).symm) _ le_rfl
  have fin : a w.length = π (K.last w) := dite_eq_left le_rfl
  rw [← fin,ch,List.take_length]
  have t := congrArg (PresentedGroup.toGroup rel) h
  rwa [map_one] at t

theorem problem_obstruction (h : (K.problem w).word = 1) : ¬ (K.problem w).D.board.atMost 6 :=
  obstruction _ _ (K.last_ne w) (K.last_trivial w (by rwa [problem_word] at h))

end Core

/-- A finitely presented, torsion-free, sofic group with an undecidable word problem. -/
def HardGroup : Prop := ∃ (n : ℕ) (rels : Set (FreeGroup (Fin n))), rels.Finite ∧
  Cert.Separate.TorsionFree (PresentedGroup rels) ∧ Sofic (PresentedGroup rels) ∧
  ¬ ComputablePred fun w : List (Fin n × Bool) =>
    PresentedGroup.mk rels (FreeGroup.mk w) = 1

/-- Hardness of index coding at six follows from the group alone. -/
theorem inseparable (h : HardGroup) : Cert.Separate.Inseparable 6 := by
  obtain ⟨n,rels,hf,free,hs,hu⟩ := h
  obtain ⟨K⟩ := exists_core hf
  let word (i : ℕ) : Word n := (Encodable.decode i).getD []
  have hw : Computable word := Computable.option_getD Computable.decode (Computable.const [])
  have back (w : Word n) : word (Encodable.encode w) = w := by simp [word]
  refine Cert.Separate.at_six free (A:=fun i => K.problem (word i)) ⟨hs,?_,?_,?_⟩
    ⟨fun i => data (K.code (word i)),
      (data_primitive.comp K.code_primitive).to_comp.comp hw,fun i => K.problem_presents _⟩
  · exact (Cert.Semi.pull (word_problem_re hf) hw).of_eq fun i => by rw [K.problem_word]
  · intro hc
    apply hu
    obtain ⟨_,hc⟩ := hc
    refine ⟨fun _ => Classical.dec _,(hc.comp Computable.encode).of_eq fun w => ?_⟩
    rw [decide_eq_decide]
    change (K.problem (word (Encodable.encode w))).word = 1 ↔ value rels w = 1
    rw [K.problem_word,back]
  exact fun i => K.problem_obstruction _

end
end RateCut.Force
