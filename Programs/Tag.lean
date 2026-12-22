import Programs.Slice

namespace RateCut.Cert.Fold
open Half Primrec
open scoped Classical
noncomputable section
variable {I : Type} {m n : ℕ}

abbrev Tag := ℕ × ℕ
def key (a : Bool × Port n) : ℕ := (Fintype.equivFin _ a).val + 1

@[simp] lemma key_eq (a b : Bool × Port n) : key a = key b ↔ a = b := by
  simp [key,Fin.val_inj]
@[simp] lemma key_ne (a : Bool × Port n) : key a ≠ 0 := Nat.succ_ne_zero _

def idAt (e : I ≃ Fin m) : Wire I n → Tag
  | none => (0,0)
  | some ((i,b),a) => ((e i).val,key (b,a))

lemma id_inj (e : I ≃ Fin m) : Function.Injective (idAt (n:=n) e) := by
  rintro (_|⟨⟨i,b⟩,a⟩) (_|⟨⟨j,c⟩,d⟩) <;> simp [idAt,Fin.val_inj,Ne.symm (key_ne _),and_assoc]

def symbol : Point n → ℕ
  | none => 0
  | some ((_,b),a) => key (b,a)

def place (i s : ℕ) : Tag := if s = 0 then (0,0) else (i,s)
lemma pplace : Primrec₂ place := Primrec.ite (Primrec.eq.comp snd (const 0))
  (const (0,0)) (fst.pair snd)

lemma id_in (e : I ≃ Fin m) (i : I) (a : Point n) :
    idAt e (inside i a) = place (e i).val (symbol a) := by
  rcases a with _|⟨⟨⟨⟩,b⟩,p⟩ <;> simp [idAt,inside,symbol,place]

def collect {α β : Type} [Finite α] (p : α → Prop) (f : α → β) : List β :=
  letI := Fintype.ofFinite {x // p x}
  (Finset.univ : Finset {x // p x}).toList.map fun z => f z.val

lemma mem_collect {α β : Type} [Finite α] {p : α → Prop} {f : α → β} {b : β} :
    b ∈ collect p f ↔ ∃ a, p a ∧ f a = b := by simp [collect]

def alphabet (n : ℕ) := collect (fun _ : Point n => True) symbol

def labels (n m : ℕ) : List Tag :=
  ((0,0) :: (List.range m).flatMap fun i => (alphabet n).map (place i)).dedup

lemma plabels (n : ℕ) : Primrec (labels n) := by
  have h : Primrec₂ (fun _ : ℕ => fun i : ℕ => (alphabet n).map (place i)) :=
    list_map (const (alphabet n)) (show Primrec₂
      (fun p : ℕ × ℕ => fun s : ℕ => place p.2 s) from pplace.comp (snd.comp fst) snd)
  exact Bundle.unique.comp (list_cons.comp (const (0,0)) (list_flatMap list_range h))

lemma covers (e : I ≃ Fin m) (t : Tag) :
    t ∈ labels n m ↔ ∃ x : Wire I n, idAt e x = t := by
  simp only [labels,List.mem_dedup,List.mem_cons,List.mem_flatMap,List.mem_range,
    List.mem_map,alphabet,mem_collect,true_and]
  constructor
  · rintro (rfl | ⟨j,hj,s,⟨a,rfl⟩,rfl⟩)
    · exact ⟨none,rfl⟩
    obtain ⟨i,hi⟩ := e.surjective ⟨j,hj⟩
    exact ⟨inside i a,by rw [id_in,hi]⟩
  rintro ⟨(_|⟨⟨i,b⟩,p⟩),rfl⟩
  · exact .inl rfl
  exact .inr ⟨_,(e i).isLt,_,⟨some (((),b),p),rfl⟩,(id_in e i (some (((),b),p))).symm⟩

end
end RateCut.Cert.Fold
