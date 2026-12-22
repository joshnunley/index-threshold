import Programs.Table

namespace RateCut.Cert.Fold
open Half
open scoped Classical
noncomputable section
variable {G : Graph} {n m : ℕ} (e : G.D ≃ Fin m)
variable {l : List Tag} {f : Wire G.D n ≃ Fin l.length}
    (hl : l = List.ofFn (fun j => idAt e (f.symm j)))

include hl in
lemma rowAt_ok (i : G.D) (a : Point n) (T : Set (Point n)) :
    rowAt l (e i).val (pat a T) =
      (idAt e (inside i a),Bundle.mask f (inside i '' T)) := by
  rw [id_in]
  refine Prod.ext rfl ?_
  dsimp only [rowAt]
  refine (Eq.trans ?_ (masked hl (inside i '' T) (fun t => t ∈ (pat a T).2.map (place (e i).val)) ?_))
  · congr 1
    funext
    exact decide_eq_decide.mpr Iff.rfl
  intro x
  simp only [List.mem_map,pat,mem_collect,Set.mem_image]
  constructor
  · rintro ⟨s,⟨y,hy,rfl⟩,hs⟩
    exact ⟨y,hy,id_inj e ((id_in e i y).trans hs)⟩
  rintro ⟨y,hy,rfl⟩
  exact ⟨_,⟨y,hy,rfl⟩,(id_in e i y).symm⟩

include hl in
lemma cross_ok (i : G.D) :
    cross n l (matrix G e) (e i).val = (idAt e (dst (n:=n) i),Bundle.mask f (old '' G.miss i)) := by
  refine Prod.ext rfl (masked hl _ (reads n (matrix G e) (e i).val) ?_)
  rintro (_|⟨⟨j,b⟩,a⟩) <;>
    simp [reads,matrix,idAt,bits,old,w,Ne.symm (key_ne _),and_comm,and_assoc]
  grind

include hl in
lemma vacant_ok : vacant l = (idAt e (none : Wire G.D n),Bundle.mask f ∅) := by
  refine Prod.ext rfl ?_
  have h := masked hl ∅ (fun _ => False) (by simp)
  simpa only [vacant,decide_false] using h

lemma mem_library (n : ℕ) (r : Pattern) :
    r ∈ library n ↔ ∃ a T, Want empty n a T ∧ pat a T = r := by
  simp [library,mem_collect]

include hl in
lemma rules_ok (x : Wire G.D n) (S : Set (Wire G.D n)) :
    (idAt e x,Bundle.mask f S) ∈ rules n l (matrix G e) ↔
      x ∉ S ∧ Want (single G.miss) n x S := by
  rw [split]
  simp only [rules,List.mem_cons,List.mem_flatMap,List.mem_range,matrix,block,
    List.mem_map,mem_library]
  constructor
  · rintro (h|⟨k,hk,wk⟩)
    · rw [vacant_ok e hl] at h
      exact .inl ⟨id_inj e (Prod.mk.inj h).1,Bundle.inj_mask f (Prod.mk.inj h).2⟩
    obtain ⟨i,hi⟩ := e.surjective ⟨k,hk⟩
    have he : k = (e i).val := by rw [hi]
    subst k
    rcases wk with hw | ⟨p,⟨a,T,ht,rfl⟩,hw⟩
    · have hu := hw.trans (cross_ok e hl i)
      exact .inr (.inr ⟨i,id_inj e (Prod.mk.inj hu.symm).1,
        Bundle.inj_mask f (Prod.mk.inj hu.symm).2⟩)
    have hu := (rowAt_ok e hl i a T).symm.trans hw
    exact .inr (.inl ⟨i,a,T,ht,id_inj e (Prod.mk.inj hu).1,
      Bundle.inj_mask f (Prod.mk.inj hu).2⟩)
  rintro (⟨rfl,rfl⟩|⟨i,a,T,h,rfl,rfl⟩|⟨i,rfl,rfl⟩)
  · exact .inl (vacant_ok e hl).symm
  · exact .inr ⟨_,(e i).isLt,.inr ⟨_,⟨a,T,h,rfl⟩,rowAt_ok e hl i a T⟩⟩
  exact .inr ⟨_,(e i).isLt,.inl (cross_ok e hl i).symm⟩

theorem table_ok {p : MatrixCode} (h : Padding.numbered G p) (n : ℕ) :
    ∃ f : Wire G.D n ≃ Fin (table n p).1, Bundle.exact_table f (table n p)
      (Want (single G.miss) n) := by
  obtain ⟨m,e,rfl⟩ := h
  obtain ⟨f,hl⟩ := Bundle.order_of (labels n m) (idAt e) (id_inj e) (List.nodup_dedup _)
    (covers (n:=n) e)
  refine ⟨f,?_⟩
  intro x S
  exact (mem_pack (r:=rules n (labels n m) (matrix G e)) (f x) (Bundle.mask f S)).trans
    (by rw [readout hl]; exact rules_ok e hl x S)
end
end RateCut.Cert.Fold
