import LP.Table

/-! The constraint syntax is finite and independent of the threshold.
    Its order and repetitions are immaterial. -/
namespace RateCut.Cert
open scoped Classical
noncomputable section

variable {G : Graph}

def listing (e : Labels G) : ℕ × System :=
  let AB := Set G.D × Set G.D
  let mono := (Finset.univ.filter (fun p : AB => p.1 ⊆ p.2)).image
    (fun p => ([index e p.1],[index e p.2]))
  let sub := Finset.univ.image (fun p : AB =>
    ([index e (p.1 ∪ p.2),index e (p.1 ∩ p.2)],[index e p.1,index e p.2]))
  let add := Finset.univ.image (fun p : G.D × Set G.D =>
    ([index e (insert p.1 p.2)],[index e p.2,0]))
  let meet := Finset.univ.image (fun i : G.D =>
    ([index e (G.miss i),0],[index e (insert i (G.miss i))]))
  (index e Set.univ,(insert ([index e ∅],[]) (mono ∪ (sub ∪ (add ∪ meet)))).toList)

theorem presents (e : Labels G) : Presents G (listing e) := by
  refine ⟨e,rfl,?_⟩
  intro r
  unfold listing
  simp only [Finset.mem_toList,Finset.mem_insert,Finset.mem_union,Finset.mem_image,
    Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro (rfl|⟨⟨A,B⟩,h,rfl⟩|⟨⟨A,B⟩,rfl⟩|⟨⟨i,A⟩,rfl⟩|⟨i,rfl⟩)
    · exact .empty
    · exact .mono _ _ h
    · exact .sub _ _
    · exact .add _ _
    exact .meet _
  intro h
  cases h with
  | empty => exact Or.inl rfl
  | mono A B h => exact .inr (.inl ⟨(A,B),h,rfl⟩)
  | sub A B => exact .inr (.inr (.inl ⟨(A,B),rfl⟩))
  | add i A => exact .inr (.inr (.inr (.inl ⟨(i,A),rfl⟩)))
  | meet i => exact .inr (.inr (.inr (.inr ⟨i,rfl⟩)))

theorem primitive_rows (u v : ℕ) : Primrec (rows u v) := by
  have times (n : ℕ) : Primrec (fun k : ℕ => List.replicate n k) := by
    induction n with
    | zero => exact Primrec.const []
    | succ n ih =>
      simp only [List.replicate_succ]
      exact Primrec.list_cons.comp Primrec.id ih
  exact Primrec.list_cons.comp (((times (v+1)).comp Primrec.fst).pair
    (Primrec.const (List.replicate u 0))) Primrec.snd

theorem semidecision {X : ℕ → Graph} {p : ℕ → ℕ × System}
    (u v : ℕ) (hp : Computable p) (h : ∀ i, Presents (X i) (p i)) :
    REPred (fun i => (X i).PMupper (Goal.value u v)) := by
  apply (search ((primitive_rows u v).to_comp.comp hp)).of_eq
  exact fun i => (check (h i)).symm

end
end RateCut.Cert
