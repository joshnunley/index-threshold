import LP.Masks

/-! Generate the additive inequalities from the rows of the missing graph. -/
namespace RateCut.Cert

def pairRows (n : ℕ) (a b : Bits) : System :=
  [([key a],[key (join n a b)]),
   ([key (join n a b),key (inter n a b)],[key a,key b])]

def edgeRow (n i : ℕ) (b : Bits) : Row := ([key (join n (one n i) b)],[key b,0])

def pairs (n : ℕ) : System :=
  (enumerate n).flatMap fun a => (enumerate n).flatMap fun b => pairRows n a b

def request (p : MatrixCode) (i : ℕ) : System :=
  let r := edgeRow p.1 i (p.2.getD i [])
  (r.2,r.1) :: (enumerate p.1).map (edgeRow p.1 i)

def syntaxOf (p : MatrixCode) : ℕ × System :=
  (key (all p.1 true),([key (all p.1 false)],[]) ::
    (pairs p.1 ++ (List.range p.1).flatMap (request p)))

open scoped Classical
noncomputable section

variable {G : Graph} {n : ℕ} (e : G.D ≃ Fin n)

lemma all_true : all n true = bits e Set.univ := by
  apply field_ext (n:=n) (by simp [all]) (by simp [bits])
  intro i
  rw [entry]
  simp [field,all,List.getD_eq_getElem?_getD]

lemma all_false : all n false = bits e ∅ := by
  apply field_ext (n:=n) (by simp [all]) (by simp [bits])
  intro i
  rw [entry]
  simp [field,all,List.getD_eq_getElem?_getD]

lemma edge (i) (B) : edgeRow n (e i).val (bits e B) =
    ([index (vars e) (insert i B)],[index (vars e) B,0]) := by
  rw [edgeRow,one_bit e,join_bits,Set.singleton_union]
  rfl

lemma pair_mem (r : Row) :
    r ∈ pairs n ↔ ∃ A B, r = ([index (vars e) A],[index (vars e) (A ∪ B)]) ∨
      r = ([index (vars e) (A ∪ B),index (vars e) (A ∩ B)],
           [index (vars e) A,index (vars e) B]) := by
  simp only [pairs,List.mem_flatMap,all_masks e]
  constructor
  · rintro ⟨_,⟨A,rfl⟩,_,⟨B,rfl⟩,h⟩
    refine ⟨A,B,?_⟩
    rw [pairRows,join_bits,inter_bits,List.mem_cons,List.mem_singleton] at h
    exact h
  rintro ⟨A,B,h⟩
  refine ⟨_,⟨A,rfl⟩,_,⟨B,rfl⟩,?_⟩
  rw [pairRows,join_bits,inter_bits,List.mem_cons,List.mem_singleton]
  exact h

theorem syntax_correct {p : MatrixCode} (hp : Agree G p) :
    Presents G (syntaxOf p) := by
  obtain ⟨f,hf⟩ := hp
  refine ⟨vars f,?_,?_⟩
  · change key (all p.1 true) = _
    rw [all_true f]
    rfl
  intro r
  change r ∈ ([key (all p.1 false)],[]) :: (pairs p.1 ++ _) ↔ _
  rw [all_false f,List.mem_cons,List.mem_append,pair_mem f,List.mem_flatMap]
  constructor
  · rintro (rfl|⟨A,B,rfl|rfl⟩|⟨j,hj,hr⟩)
    · exact .empty
    · exact .mono _ _ Set.subset_union_left
    · exact .sub _ _
    have h := List.mem_range.mp hj
    obtain ⟨i,hi⟩ := f.surjective ⟨j,h⟩
    rw [← show (f i).val = j from congrArg Fin.val hi] at hr
    simp only [request,hf,edge f,List.mem_cons,List.mem_map,all_masks f] at hr
    rcases hr with rfl|⟨_,⟨A,rfl⟩,rfl⟩
    · exact .meet _
    rw [edge]
    exact .add _ _
  intro h
  cases h with
  | empty => exact Or.inl rfl
  | mono A B h =>
    exact .inr (.inl ⟨A,B,Or.inl (by rw [Set.union_eq_self_of_subset_left h])⟩)
  | sub A B => exact .inr (.inl ⟨A,B,Or.inr rfl⟩)
  | add i A =>
    refine .inr (.inr ⟨(f i).val,List.mem_range.mpr (f i).isLt,List.mem_cons.mpr (.inr ?_)⟩)
    exact List.mem_map.mpr ⟨_,(all_masks f _).mpr ⟨A,rfl⟩,edge f i A⟩
  | meet i =>
    refine .inr (.inr ⟨(f i).val,List.mem_range.mpr (f i).isLt,?_⟩)
    simp only [request,hf,edge f,List.mem_cons]
    exact .inl trivial

end
end RateCut.Cert
