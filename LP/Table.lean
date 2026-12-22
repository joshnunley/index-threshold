import LP.Integral
import LP.Search

/-! A finite presentation of precisely the integer inequalities.
    Slot zero is the scale. Each subset gets one positive slot. -/
namespace RateCut.Cert
open scoped Classical
noncomputable section

variable {G : Graph} {u v : ℕ}

abbrev Labels (G : Graph) := Set G.D ↪ ℕ
def index (e : Labels G) (A : Set G.D) := e A + 1

inductive Rule (e : Labels G) : Row → Prop
  | empty : Rule e ([index e ∅],[])
  | mono (A B) (h : A ⊆ B) : Rule e ([index e A],[index e B])
  | sub (A B) : Rule e ([index e (A ∪ B),index e (A ∩ B)],[index e A,index e B])
  | add (i A) : Rule e ([index e (insert i A)],[index e A,0])
  | meet (i) : Rule e ([index e (G.miss i),0],[index e (insert i (G.miss i))])

def Presents (G : Graph) (p : ℕ × System) :=
  ∃ e : Labels G, p.1 = index e Set.univ ∧ ∀ r, r ∈ p.2 ↔ Rule e r

def rows (u v : ℕ) (p : ℕ × System) : System :=
  (List.replicate (v+1) p.1,List.replicate u 0) :: p.2

def slot (x : List ℕ) (e : Labels G) (A : Set G.D) := x.getD (index e A) 0

lemma replicate (x : List ℕ) (n i : ℕ) :
    val x (List.replicate n i) = n * x.getD i 0 := by
  induction n with
  | zero => simp [val]
  | succ n ih =>
    rw [List.replicate_succ]
    change x.getD i 0 + val x (List.replicate n i) = _
    rw [ih,add_comm,Nat.succ_mul]

theorem accepts_rows {p : ℕ × System} (e : Labels G) (top : p.1 = index e Set.univ)
    (pres : ∀ r, r ∈ p.2 ↔ Rule e r) (x : List ℕ) :
    accepts x (rows u v p) = true ↔ Witness G u v (x.getD 0 0) (slot x e) := by
  rw [accepts_iff]
  simp only [rows,List.forall_mem_cons,replicate,top,pres]
  constructor
  · rintro ⟨pos,bound,h⟩
    have zero := h _ (.empty)
    have mono (A B) (hs : A ⊆ B) := h _ (.mono A B hs)
    have sub (A B) := h _ (.sub A B)
    have add (i A) := h _ (.add i A)
    have meet (i) := h _ (.meet i)
    simp [val] at zero mono sub add meet
    exact ⟨pos,zero,mono,sub,add,bound,fun i => le_antisymm (add i _) (meet i)⟩
  intro a
  refine ⟨a.positive,a.bound,?_⟩
  intro r hr
  cases hr with
  | empty => simpa [val,slot] using a.zero
  | mono A B h => simpa [val,slot] using a.mono A B h
  | sub A B => simpa [val,slot] using a.sub A B
  | add i A => simpa [val,slot] using a.add i A
  | meet i => simpa [val,slot] using (a.meet i).ge

theorem check {p : ℕ × System} (h : Presents G p) :
    G.PMupper (Goal.value u v) ↔ ∃ x, accepts x (rows u v p) = true := by
  obtain ⟨e,top,pres⟩ := h
  rw [integral]
  constructor
  · rintro ⟨s,a,w⟩
    let f := Function.extend e a (fun _ => 0)
    let n := Finset.univ.sup e + 1
    let x := s :: (List.range n).map f
    have he : slot x e = a := by
      funext A
      have hA : e A < n := Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ A))
      have fe : f (e A) = a A := e.injective.extend_apply a _ A
      simp [slot,x,index,List.getD_eq_getElem?_getD,hA,fe]
    refine ⟨x,(accepts_rows e top pres x).mpr ?_⟩
    rwa [he]
  rintro ⟨x,hx⟩
  exact ⟨_,_,(accepts_rows e top pres x).mp hx⟩

end
end RateCut.Cert
