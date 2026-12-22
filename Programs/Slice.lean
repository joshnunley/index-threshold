import Programs.Receiver

namespace RateCut.Cert.Fold
open Half
open scoped Classical
noncomputable section

variable {I : Type} {n : ℕ}
abbrev Point (n : ℕ) := Wire Unit n
def inside (i : I) : Point n → Wire I n
  | none => none
  | some ((_,b),a) => some ((i,b),a)

lemma inside_inj (i : I) : Function.Injective (inside (n:=n) i) := by
  rintro (_|⟨⟨⟨⟩,b⟩,a⟩) (_|⟨⟨⟨⟩,b'⟩,a'⟩) <;> simp [inside]

def tests (l : I × Bool) (c : Check) (j : Option (Fin n)) :=
  (hide l c ∪ Set.range (testAt l c)) \ {testAt l c j}

lemma inside_tests (i : I) (b : Bool) (c : Check) (j : Option (Fin n)) :
    inside i '' tests ((),b) c j = tests (i,b) c j := by
  unfold tests
  rw [Set.image_sdiff (inside_inj i),Set.image_singleton,Set.image_union,
    ← Set.range_comp]
  have he : inside i '' (hide (n:=n) ((),b) c) = hide (i,b) c := by
    cases c <;> simp [hide,w,inside]
  rw [he]
  rfl

def empty : Game Unit := fun _ _ => False

lemma inject_want {x : Point n} {S : Set (Point n)} (G : Game I) (i : I)
    (h : Want empty n x S) : Want G n (inside i x) (inside i '' S) := by
  cases h with
  | single p => rw [Set.image_empty]; exact .single _
  | first l => rw [Set.image_singleton]; exact .first (i,l.2)
  | second l => rw [Set.image_insert_eq,Set.image_singleton]; exact .second (i,l.2)
  | dl l => rw [Set.image_insert_eq,Set.image_singleton]; exact .dl (i,l.2)
  | dr l => rw [Set.image_insert_eq,Set.image_singleton]; exact .dr (i,l.2)
  | separate _ => rw [Set.image_singleton]; exact .separate i
  | check l c j =>
    rcases l with ⟨⟨⟩,b⟩
    change Want G n _ (inside i '' tests ((),b) c j)
    rw [inside_tests]
    exact .check (i,b) c j
  | simulate _ _ _ hg => exact False.elim hg

lemma no_self {x : Wire I n} {S : Set (Wire I n)} {G : Game I} (h : Want G n x S) :
    x ∉ S := by
  cases h <;> simp [dst,old,w]

theorem split (G : Graph) (x : Wire G.D n) (S : Set (Wire G.D n)) :
    (x ∉ S ∧ Want (single G.miss) n x S) ↔
    (x = none ∧ S = ∅) ∨
    (∃ i : G.D, ∃ a : Point n, ∃ T, Want empty n a T ∧ inside i a = x ∧ inside i '' T = S) ∨
    (∃ i : G.D, dst i = x ∧ old '' G.miss i = S) := by
  rw [and_iff_right_of_imp no_self]
  constructor
  · intro h
    cases h with
    | single =>
      rcases x with _|⟨⟨i,b⟩,a⟩
      · exact .inl ⟨rfl,rfl⟩
      exact .inr (.inl ⟨i,some (((),b),a),_,.single _,rfl,Set.image_empty _⟩)
    | first l => exact .inr (.inl ⟨l.1,_,_,.first ((),l.2),rfl,Set.image_singleton⟩)
    | second l => exact .inr (.inl ⟨l.1,_,_,.second ((),l.2),rfl,by
        rw [Set.image_insert_eq,Set.image_singleton]; rfl⟩)
    | dl l => exact .inr (.inl ⟨l.1,_,_,.dl ((),l.2),rfl,by
        rw [Set.image_insert_eq,Set.image_singleton]; rfl⟩)
    | dr l => exact .inr (.inl ⟨l.1,_,_,.dr ((),l.2),rfl,by
        rw [Set.image_insert_eq,Set.image_singleton]; rfl⟩)
    | separate i => exact .inr (.inl ⟨i,_,_,.separate (),rfl,Set.image_singleton⟩)
    | check l c j => exact .inr (.inl ⟨l.1,_,_,.check ((),l.2) c j,rfl,inside_tests _ _ _ _⟩)
    | simulate i J _ hg =>
      change J = G.miss i at hg
      exact .inr (.inr ⟨i,rfl,congrArg _ hg.symm⟩)
  rintro (⟨rfl,rfl⟩|⟨i,a,T,h,rfl,rfl⟩|⟨i,rfl,rfl⟩)
  · exact .single _
  · exact inject_want _ _ h
  exact .simulate i _ (G.loop i) rfl

end
end RateCut.Cert.Fold
