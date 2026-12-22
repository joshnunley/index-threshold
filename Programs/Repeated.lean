import Programs.Repetition

namespace RateCut.Cert.Copies
open scoped Classical
noncomputable section

variable {A : Board} {c : Bundle.Spec} {b : ℕ}

def key {I : Type} {n : ℕ} (e : I ≃ Fin n) (x : Fin b × I) : Fold.Tag :=
  (x.1.val,(e x.2).val)

lemma order (e : A.D ≃ Fin c.1) :
    ∃ f : (Fin b × A.D) ≃ Fin (labels b c.1).length,
      labels b c.1 = List.ofFn (fun j => key e (f.symm j)) := by
  apply Bundle.order_of (labels b c.1) (key e)
  · rintro ⟨j,x⟩ ⟨k,y⟩
    simp [key,Fin.val_inj]
  · exact List.nodup_dedup _
  intro t
  simp only [labels,List.mem_dedup,List.mem_flatMap,List.mem_range,List.mem_map]
  constructor
  · rintro ⟨j,hj,x,hx,rfl⟩
    exact ⟨(⟨j,hj⟩,e.symm ⟨x,hx⟩),by simp [key]⟩
  rintro ⟨⟨j,x⟩,rfl⟩
  exact ⟨_,j.isLt,_,(e x).isLt,rfl⟩

variable {e : A.D ≃ Fin c.1}
  {f : (Fin b × A.D) ≃ Fin (labels b c.1).length}
  (he : Bundle.exact_table e c A.game)
  (hf : labels b c.1 = List.ofFn (fun j => key e (f.symm j)))

include hf
lemma entry_ok (i : A.D) (j : Fin b) (J : Set A.D) :
    entry (labels b c.1) j.val ((e i).val,Bundle.mask e J) =
      (key e (j,i),Bundle.mask f (A.others b j J)) := by
  refine Prod.ext rfl ?_
  dsimp only [entry]
  refine Eq.trans ?_ (Fold.masked hf (A.others b j J)
    (fun y => ¬ y.1 = j.val ∨ (Bundle.mask e J).getD y.2 false = true) ?_)
  · congr 1
    funext
    exact decide_eq_decide.mpr Iff.rfl
  rintro ⟨k,x⟩
  simp [key,Fin.val_inj,Board.others,-List.getD_eq_getElem?_getD]

include he
lemma entries_ok (z : Fold.Entry) :
    z ∈ entries b c ↔ ∃ x : Fin b × A.D, ∃ S, A.Many b x S ∧
      (key e x,Bundle.mask f S) = z := by
  simp only [entries,List.mem_flatMap,List.mem_range]
  constructor
  · rintro ⟨j,hj,⟨i,v⟩,h,hz⟩
    unfold emit at hz
    split at hz
    · rename_i hv
      obtain ⟨hi,hl⟩ := hv
      obtain ⟨x,hx⟩ := e.surjective ⟨i,hi⟩
      have hx' : i = (e x).val := by rw [hx]
      obtain ⟨J,rfl⟩ := Bundle.all_masks e v hl
      rw [hx'] at h
      obtain ⟨hs,ha⟩ := (he x J).mp h
      apply List.mem_singleton.mp at hz
      rw [hx'] at hz
      exact ⟨_,_,.mk x J ⟨j,hj⟩ hs ha,
        (entry_ok hf x ⟨j,hj⟩ J).symm.trans hz.symm⟩
    contradiction
  rintro ⟨x,S,hm,rfl⟩
  cases hm with
  | mk i J j hi hg =>
    refine ⟨_,j.isLt,_,(he i J).mpr ⟨hi,hg⟩,?_⟩
    have hv : valid c.1 ((e i).val,Bundle.mask e J) :=
      ⟨(e i).isLt,by simp [Bundle.mask]⟩
    simp [emit,hv,entry_ok hf i j J]

omit he hf in
theorem many_ok (h : Bundle.represents A c) (b : ℕ) :
    Bundle.represents (A.repeatGame b) (many b c) := by
  obtain ⟨u,hu⟩ := h
  obtain ⟨g,hg⟩ := order (A:=A) (c:=c) (b:=b) u
  refine ⟨g,?_⟩
  change ∀ (x : Fin b × A.D) (S : Set (Fin b × A.D)), _
  intro x S
  change ((g x).val,Bundle.mask g S) ∈ (Fold.pack (labels b c.1) (entries b c)).2 ↔
    x ∉ S ∧ A.Many b x S
  rw [Fold.mem_pack,Fold.readout hg,entries_ok hu hg]
  constructor
  · rintro ⟨y,T,h,hw⟩
    have heq : y = x := by
      have h' := (Prod.mk.inj hw).1
      simpa [key,Fin.val_inj,Prod.ext_iff] using h'
    subst y
    obtain rfl := Bundle.inj_mask g (Prod.mk.inj hw).2
    refine ⟨?_,h⟩
    cases h with
    | mk i J j hi hg => simp [Board.others,hi]
  exact fun h => ⟨x,S,h.2,rfl⟩

end
end RateCut.Cert.Copies
