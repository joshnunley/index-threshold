import Threshold.RateHalf

/-! Forcing half a unit by the diagonal construction. -/

namespace RateCut
open Finset Function
open scoped Classical
noncomputable section

variable {D : Type} {r : ℝ}

/-- The diagonal D in the hand proof is d below. The other two axes v,w
are disjoint modulo the anchor u. -/
lemma half_bound (f : Box D r) (u x b v w d y : D)
    (hu : f.g {u} = 1) (hy : f.g {y} = 1)
    (hv : f.g {v,u} = f.g {u} + 1)
    (hw : f.g {w,u,v} = f.g {u,v} + 1)
    (hd : f.g {d,u,v} = f.g {u,v} + 1)
    (hd' : f.g {d,u,w} = f.g {u,w} + 1)
    (h1 : f.g {u,v,x,b} ≤ 2)
    (h2 : f.g {u,w,y} ≤ 2)
    (h3 : f.g {x,d,y} ≤ 2)
    (h4 : f.g {u,x,b,y} ≤ 2) :
    f.g {u,x,b} + f.g {u,x} ≤ 3 := by
  have hv' : f.g {u,v} = 2 := by
    rw [show ({u,v} : Set D) = {v,u} by grind,hv,hu]; norm_num
  have hw' : f.g {u,w} = 2 := by
    rw [show ({u,w} : Set D) = {w,u} by grind,
      f.lower hw (show ({u} : Set D) ⊆ {u,v} by grind),hu]
    norm_num
  have hp1 := f.merge {d,u,x} {u,v,x,b} (U:={d,u,v}) (T:={u,x}) (by grind) (by grind)
  have hp2 := f.merge {d,y} {u,w,y} (U:={d,u,w}) (T:={y}) (by grind) (by grind)
  have hp3 := f.merge {x,d,y} {d,u,y} (U:={d,u,x}) (T:={d,y}) (by grind) (by grind)
  have hp4 := f.add d {u,y}
  have hux : f.g {u,x} ≤ f.g {u,y} := by
    linarith only [hv',hw',hd,hd',h1,h2,h3,hy,hp1,hp2,hp3,hp4]
  have hp5 := f.merge {u,v,x,b} {u,x,b,y} (U:={u,v,y}) (T:={u,x,b}) (by grind) (by grind)
  have hp6 := f.merge {u,v,y} {u,w,y} (U:={w,u,v}) (T:={u,y}) (by grind) (by grind)
  linarith only [hv',hw,h1,h2,h4,hp5,hp6,hux]

namespace Half
variable {I : Type} [Fintype I] {n : ℕ} {G : Game I}
    {f : Box (Wire I n) (price n)}

lemma slots (hf : f.Meets (Want G n)) (l : I × Bool) :
    f.g {none,w l .payload,w l .mate} + f.g {none,w l .payload} ≤ 3 :=
  half_bound f none (w l .payload) (w l .mate) (w l .first) (w l .second)
    (w l .diagonal) (w l .copy)
    (hf.one (proper G n) _) (hf.one (proper G n) _)
    (hf _ _ (by simp [w]) (.first l))
    (hf _ _ (by simp [w]) (.second l))
    (hf _ _ (by simp [w]) (.dl l))
    (hf _ _ (by simp [w]) (.dr l))
    (hide_cap _ hf l .left) (hide_cap _ hf l .right)
    (hide_cap _ hf l .link) (hide_cap _ hf l .joint)

lemma main_rank (hf : f.Meets (Want G n)) (i : I) :
    f.g {none,old i} = 3/2 ∧ f.g {none,old i,dst i} = 3/2 := by
  have ha := slots hf (i,false)
  have hc := slots hf (i,true)
  let a := old (n:=n) i
  let c := w (n:=n) (i,true) .payload
  let b := dst (n:=n) i
  change f.g {none,a,b} + f.g {none,a} ≤ 3 at ha
  have ha' := f.mono (show ({none,a} : Set (Wire I n)) ⊆ {none,a,b} by grind)
  have hc' := f.mono (show ({none,c} : Set (Wire I n)) ⊆ {none,c,w (i,true) .mate} by grind)
  have hj := hf _ _ (by simp [old,w]) (.separate i)
  have hca := f.merge {none,a} {none,c} (U:={a,c}) (T:={none}) (by grind) (by grind)
  change f.g {a,c} = f.g {c} + 1 at hj
  change f.g {none,c,w (i,true) .mate} + f.g {none,c} ≤ 3 at hc
  change f.g {none,a} = 3/2 ∧ f.g {none,a,b} = 3/2
  constructor <;> linarith [hf.one (proper G n) c,hf.one (proper G n) none]

lemma payload (hf : f.Meets (Want G n)) :
    Payload G (before n) (1/2) old {none} f := by
  constructor
  · apply (f.cap _).trans
    rw [hf.one (proper G n) _]
    unfold price before
    linarith
  intro i J hi hg
  have hu := hf.one (proper G n) none
  have ⟨h1,h2⟩ := main_rank hf i
  rcases J.eq_empty_or_nonempty with h|⟨j,hj⟩
  · rw [h,Set.image_empty,Set.union_empty,
      show insert (old (n:=n) i) {none} = ({none,old i} : Set (Wire I n)) by grind,h1,hu]
    norm_num
  have hreq := hf _ _ (by simp [Set.mem_image,dst,old,w]) (Want.simulate i J hi hg)
  let T : Set (Wire I n) := old '' J
  have hsub : old j ∈ T := Set.mem_image_of_mem _ hj
  have ht := f.merge {none,old j} T (U:={none} ∪ T) (T:={old j}) (by grind) (by grind)
  have hk := f.merge {none,old i,dst i} (insert (old i) ({none} ∪ T))
    (U:=insert (dst i) T) (T:={none,old i}) (by grind) (by grind)
  change f.g (insert (dst i) T) = f.g T + 1 at hreq
  change f.g (insert (old i) ({none} ∪ T)) ≥ f.g ({none} ∪ T) + 1/2
  linarith [(main_rank hf j).1,hf.one (proper G n) (old j)]

theorem down : Broadcast (Want G n) (price n) → Broadcast G (before n) := by
  intro h
  refine (contract (ι:=old (n:=n)) old_inj (T:={none}) ?_ (k:=before n) (e:=1/2)
    (by unfold before; positivity) (by norm_num) (by norm_num)
    (fun _ hf => payload hf) h.possible).broadcast
  rw [Set.disjoint_right]
  rintro _ ⟨i,rfl⟩
  simp [old,w]

end Half

end
end RateCut
