import Programs.Lists

namespace RateCut.Cert.DiagramCode
open Source Mark
open scoped Classical
noncomputable section

variable {L P Q : Type} {c : Data} {D : Diagram L P Q}
  {e : L ≃ Fin c.1.1} {p : P ≃ Fin c.1.2} {f : Mark L P ≃ Fin (labels c).length}
  (h : Describes c D e p)
  (hf : labels c = List.ofFn (fun j => label e p (f.symm j)))

def claim (e : L ≃ Fin c.1.1) (p : P ≃ Fin c.1.2) (f : Mark L P ≃ Fin (labels c).length)
    (x : Mark L P) (S : Set (Mark L P)) : Fold.Entry :=
  (label e p x,Bundle.mask f (insert x S)ᶜ)

include hf
lemma entry_ok (x : Mark L P) {s : Tag → Prop} {S : Set (Mark L P)}
    (hs : ∀ y, s (label e p y) ↔ y ∈ S) :
    entry (labels c) (label e p x) s = claim (c:=c) e p f x S := by
  refine Prod.ext rfl ?_
  dsimp only [entry,claim]
  refine Eq.trans ?_ (Fold.masked hf (insert x S)ᶜ (fun y => ¬ y = label e p x ∧ ¬ s y) ?_)
  · congr 1
    funext
    exact decide_eq_decide.mpr Iff.rfl
  intro y
  simp [hs,(inj e p).eq_iff]

lemma rowList_ok (z : Fold.Entry) {s : Tag → Prop} {S : Set (Mark L P)}
    (hs : ∀ y, s (label e p y) ↔ y ∈ S) :
    z ∈ rowList (labels c) s ↔
      ∃ x ∈ S, claim (c:=c) e p f x (S \ {x}) = z := by
  have hc (x : Mark L P) : entry (labels c) (label e p x) s =
      claim (c:=c) e p f x (S \ {x}) := by
    rw [entry_ok hf x hs]
    have hx : insert x (S \ {x}) = insert x S := by ext y; simp
    unfold claim
    rw [hx]
  simp only [rowList,List.mem_flatMap,cover e p]
  constructor
  · rintro ⟨_,⟨x,rfl⟩,hz⟩
    by_cases hx : x ∈ S
    · exact ⟨x,hx,by simpa [row,hs,hx,hc,eq_comm] using hz⟩
    simp [row,hs,hx] at hz
  rintro ⟨x,hx,rfl⟩
  exact ⟨_,⟨x,rfl⟩,by simp [row,hs,hx,hc]⟩

include h in
lemma local_ok (z : Fold.Entry) :
    z ∈ localRows c ↔ ∃ i x, x ∈ D.localRow i ∧
      claim (c:=c) e p f x (D.localRow i \ {x}) = z := by
  simp only [localRows,List.mem_flatMap,node_mem]
  constructor
  · rintro ⟨_,⟨i,rfl⟩,hz⟩
    exact ⟨i,(rowList_ok hf z (atNode_ok h i)).mp hz⟩
  rintro ⟨i,hz⟩
  exact ⟨_,⟨i,rfl⟩,(rowList_ok hf z (atNode_ok h i)).mpr hz⟩

lemma global_ok (z : Fold.Entry) :
    z ∈ globalRows c ↔ ∃ b x, x ∈ Diagram.globalRow L P b ∧
      claim (c:=c) e p f x (Diagram.globalRow L P b \ {x}) = z := by
  unfold globalRows
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨b,_,hz⟩
    exact ⟨b,(rowList_ok hf z (allData_ok b)).mp hz⟩
  rintro ⟨b,hz⟩
  exact ⟨b,by cases b <;> simp,(rowList_ok hf z (allData_ok b)).mpr hz⟩

end
end RateCut.Cert.DiagramCode
