import LP.Table

/-! All subsets as Boolean vectors. Ordinary adjacency data consist
    of a size and one row of unknown messages per vertex. -/
namespace RateCut.Cert
open scoped Classical

abbrev Bits := List Bool
abbrev MatrixCode := ℕ × List Bits

def enumerate : ℕ → List Bits
  | 0 => [[]]
  | n+1 => (enumerate n).flatMap (fun x => [false :: x,true :: x])

lemma mem_enum (b : Bits) (n : ℕ) : b ∈ enumerate n ↔ b.length = n := by
  induction n generalizing b with
  | zero => simp [enumerate]
  | succ n ih =>
    cases b with
    | nil => simp [enumerate]
    | cons c x => cases c <;> simp [enumerate,ih]

def field (b : Bits) (i : ℕ) := b.getD i false
def join (n : ℕ) (b c : Bits) :=
  (List.range n).map (fun i => field b i || field c i)
def inter (n : ℕ) (b c : Bits) :=
  (List.range n).map (fun i => field b i && field c i)
def one (n k : ℕ) := (List.range n).map (fun i => decide (i = k))
def all (n : ℕ) (t : Bool) := (List.range n).map (fun _ => t)
def key (b : Bits) := Encodable.encode b + 1

noncomputable section

variable {G : Graph} {n : ℕ} (e : G.D ≃ Fin n)

def bits (e : G.D ≃ Fin n) (A : Set G.D) :=
  List.ofFn (fun i => decide (e.symm i ∈ A))

lemma entry (A : Set G.D) (i : Fin n) :
    field (bits e A) i.val = decide (e.symm i ∈ A) := by
  simp [field,bits,List.getD_eq_getElem?_getD]

lemma bits_injective : Function.Injective (bits e) := by
  intro A B h
  ext i
  have hi := congrArg (fun t => field t (e i).val) h
  simpa only [entry,Equiv.symm_apply_apply,decide_eq_decide] using hi

def vars (e : G.D ≃ Fin n) : Labels G :=
  ⟨fun A => Encodable.encode (bits e A),Encodable.encode_injective.comp (bits_injective e)⟩

lemma field_ext {a b : Bits} (ha : a.length = n) (hb : b.length = n)
    (h : ∀ i : Fin n, field a i.val = field b i.val) : a = b := by
  apply List.ext_getElem (ha.trans hb.symm)
  intro i hi hj
  simpa [field,List.getD_eq_getElem?_getD,hi,hj] using h ⟨i,ha ▸ hi⟩

lemma all_masks (a : Bits) : a ∈ enumerate n ↔ ∃ A, a = bits e A := by
  rw [mem_enum]
  constructor
  · intro ha
    refine ⟨{ j | field a (e j).val = true },field_ext ha (by simp [bits]) ?_⟩
    intro i
    simp [entry]
  rintro ⟨_,rfl⟩
  simp [bits]

lemma join_bits (A B) : join n (bits e A) (bits e B) = bits e (A ∪ B) := by
  apply field_ext (n:=n) (by simp [join]) (by simp [bits])
  intro i
  rw [entry]
  simp [join,field,List.getD_eq_getElem?_getD,bits]

lemma inter_bits (A B) : inter n (bits e A) (bits e B) = bits e (A ∩ B) := by
  apply field_ext (n:=n) (by simp [inter]) (by simp [bits])
  intro i
  rw [entry]
  simp [inter,field,List.getD_eq_getElem?_getD,bits]

lemma one_bit (j) : one n (e j).val = bits e {j} := by
  apply field_ext (n:=n) (by simp [one]) (by simp [bits])
  intro i
  rw [entry]
  simp [one,field,List.getD_eq_getElem?_getD,Equiv.symm_apply_eq,Fin.ext_iff]

def Agree (G : Graph) (p : MatrixCode) :=
  ∃ e : G.D ≃ Fin p.1, ∀ i, p.2.getD (e i).val [] = bits e (G.miss i)

end
end RateCut.Cert
