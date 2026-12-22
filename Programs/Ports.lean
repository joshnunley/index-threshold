import Programs.Rows

namespace RateCut.Cert.DiagramCode
open Source Mark
open scoped Classical
noncomputable section

variable {L P Q : Type} {c : Data} {D : Diagram L P Q}
  {e : L ≃ Fin c.1.1} {p : P ≃ Fin c.1.2} {f : Mark L P ≃ Fin (labels c).length}
  (h : Describes c D e p)
  (hf : labels c = List.ofFn (fun j => label e p (f.symm j)))

include hf
lemma sum_ok (z : Fold.Entry) :
    z ∈ sumRows c ↔ ∃ i, claim (c:=c) e p f (out i) (Diagram.fromSum L P i) = z := by
  simp only [sumRows,List.mem_map,node_mem]
  constructor
  · rintro ⟨_,⟨i,rfl⟩,rfl⟩
    exact ⟨i,(entry_ok hf (out i) (spread_ok i)).symm⟩
  rintro ⟨i,rfl⟩
  exact ⟨_,⟨i,rfl⟩,entry_ok hf (out i) (spread_ok i)⟩

include h
lemma port_ok (z : Fold.Entry) :
    z ∈ portRows c ↔ ∃ s, claim (c:=c) e p f (out (D.a s)) (D.fromPort s) = z := by
  simp only [portRows,List.mem_map,h.ports]
  constructor
  · rintro ⟨_,⟨s,rfl⟩,rfl⟩
    exact ⟨s,(entry_ok hf (out (D.a s)) (byPort_ok h s)).symm⟩
  rintro ⟨s,rfl⟩
  exact ⟨_,⟨s,rfl⟩,entry_ok hf (out (D.a s)) (byPort_ok h s)⟩

lemma square_ok (z : Fold.Entry) :
    z ∈ squareRows c ↔ ∃ q, claim (c:=c) e p f (out 0) (D.fromSquare q) = z := by
  simp only [squareRows,List.mem_map,h.squares]
  constructor
  · rintro ⟨_,⟨q,rfl⟩,rfl⟩
    exact ⟨q,(entry_ok hf (out 0) (bySquare_ok q)).symm⟩
  rintro ⟨q,rfl⟩
  exact ⟨_,⟨q,rfl⟩,entry_ok hf (out 0) (bySquare_ok q)⟩

lemma pair_ok :
    pairRow c = claim (c:=c) e p f (mask D.marked) D.fromPair := by
  unfold pairRow
  rw [h.mark]
  exact entry_ok hf (mask D.marked) (byPair_ok h)

lemma assemble_ok (z : Fold.Entry) :
    z ∈ assemble c ↔ ∃ t S, D.Want t S ∧ claim (c:=c) e p f t S = z := by
  simp only [assemble,List.mem_append,List.mem_singleton]
  rw [local_ok h hf,global_ok hf,sum_ok hf,port_ok h hf,square_ok h hf,pair_ok h hf]
  constructor
  · rintro (⟨i,x,hx,rfl⟩|⟨b,x,hx,rfl⟩|⟨i,rfl⟩|⟨s,rfl⟩|⟨q,rfl⟩|rfl)
    · exact ⟨_,_,.row i x hx,rfl⟩
    · exact ⟨_,_,.check b x hx,rfl⟩
    · exact ⟨_,_,.spread i,rfl⟩
    · exact ⟨_,_,.port s,rfl⟩
    · exact ⟨_,_,.square q,rfl⟩
    exact ⟨_,_,.pair,rfl⟩
  rintro ⟨x,S,hx,rfl⟩
  cases hx with
  | row i t ht => exact .inl ⟨i,_,ht,rfl⟩
  | check b t ht => exact .inr (.inl ⟨b,_,ht,rfl⟩)
  | spread i => exact .inr (.inr (.inl ⟨i,rfl⟩))
  | port s => exact .inr (.inr (.inr (.inl ⟨s,rfl⟩)))
  | square q => exact .inr (.inr (.inr (.inr (.inl ⟨q,rfl⟩))))
  | pair => exact .inr (.inr (.inr (.inr (.inr rfl))))
end
end RateCut.Cert.DiagramCode
