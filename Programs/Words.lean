import Programs.Grid

/-! A primitive recursive check of an unrestricted storage set, listed word by word. -/

namespace RateCut.Cert.Words
open Published Finset
open scoped Classical

abbrev Code := ℕ × List (List ℕ)

/-- Words of the right length over q letters, such that the known messages determine each
    demand, and with rate below m/(b+1). -/
def Checks (a : MatrixCode) (m b : ℕ) (w : Code) : Prop :=
  1 < w.1 ∧ 0 < w.2.length ∧
  (∀ x ∈ w.2, x.length = a.1 ∧ ∀ i ∈ List.range a.1, x.getD i 0 < w.1) ∧
  (∀ x ∈ w.2, ∀ y ∈ w.2, ∀ i ∈ List.range a.1,
    (∀ j ∈ List.range a.1, Padding.arc a i j = true → x.getD j 0 = y.getD j 0) →
      x.getD i 0 = y.getD i 0) ∧
  w.1^(a.1*(b+1)) < w.2.dedup.length^(b+1) * w.1^m

theorem primitive {α : Type} [Primcodable α] {a : α → MatrixCode} {m b : α → ℕ} {w : α → Code}
    (ha : Primrec a) (hm : Primrec m) (hb : Primrec b) (hw : Primrec w) :
    PrimrecPred fun x => Checks (a x) (m x) (b x) (w x) := by
  have hq := Prim.first hw
  have hl := Prim.second hw
  have hn := Prim.first ha
  have h1 : PrimrecPred fun x => ∀ y ∈ (w x).2, y.length = (a x).1 ∧
      ∀ i ∈ List.range (a x).1, y.getD i 0 < (w x).1 := by
    refine Prim.all hl (Prim.conj (Prim.eq (Prim.length Primrec.snd) (hn.comp Primrec.fst))
      (Prim.all (Prim.range (hn.comp Primrec.fst)) ?_))
    exact Prim.lt (Prim.getD (Primrec.snd.comp Primrec.fst) Primrec.snd)
      (hq.comp (Primrec.fst.comp Primrec.fst))
  have up {β : Type} [Primcodable β] {f : α → β} (hf : Primrec f) :
      Primrec fun x : ((α × List ℕ) × List ℕ) × ℕ => f x.1.1.1 :=
    hf.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
  have hx : Primrec fun x : ((α × List ℕ) × List ℕ) × ℕ => x.1.1.2 :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hy : Primrec fun x : ((α × List ℕ) × List ℕ) × ℕ => x.1.2 :=
    Primrec.snd.comp Primrec.fst
  have h2 : PrimrecPred fun x : ((α × List ℕ) × List ℕ) × ℕ =>
      (∀ j ∈ List.range (a x.1.1.1).1, Padding.arc (a x.1.1.1) x.2 j = true →
        x.1.1.2.getD j 0 = x.1.2.getD j 0) → x.1.1.2.getD x.2 0 = x.1.2.getD x.2 0 := by
    refine Prim.imp (Prim.all (Prim.range (up hn)) (Prim.imp (Prim.eq (Prim.arc
      ((up ha).comp Primrec.fst) (Primrec.snd.comp Primrec.fst) Primrec.snd)
      (Primrec.const true)) (Prim.eq (Prim.getD (hx.comp Primrec.fst) Primrec.snd)
      (Prim.getD (hy.comp Primrec.fst) Primrec.snd)))) ?_
    exact Prim.eq (Prim.getD hx Primrec.snd) (Prim.getD hy Primrec.snd)
  have h3 : PrimrecPred fun x => ∀ y ∈ (w x).2, ∀ z ∈ (w x).2, ∀ i ∈ List.range (a x).1,
      (∀ j ∈ List.range (a x).1, Padding.arc (a x) i j = true → y.getD j 0 = z.getD j 0) →
        y.getD i 0 = z.getD i 0 :=
    Prim.all hl (Prim.all (hl.comp Primrec.fst)
      (Prim.all (Prim.range (hn.comp (Primrec.fst.comp Primrec.fst))) h2))
  have hs := Prim.add hb (Primrec.const 1)
  exact Prim.conj (Prim.lt (Primrec.const 1) hq) (Prim.conj
    (Prim.lt (Primrec.const 0) (Prim.length hl)) (Prim.conj h1 (Prim.conj h3
      (Prim.lt (Prim.pow hq (Prim.mul hn hs)) (Prim.mul
        (Prim.pow (Prim.length (Prim.dedup hl)) hs) (Prim.pow hq hm))))))

noncomputable section
variable {G : Graph} {n m b : ℕ}

lemma known_arc (e : G.D ≃ Fin n) (i j : G.D) :
    Padding.arc (ordinary G e) (e i).val (e j).val = true ↔ j ∈ (insert i (G.miss i))ᶜ := by
  rw [Grid.ordinary_arc,Set.mem_compl_iff,Set.mem_insert_iff,not_or,ne_eq,eq_comm]

/-- The comparison of integer powers is the strict bound for the rate of a storage set. -/
lemma cost {q s n : ℕ} (hq : 1 < q) (hs : 0 < s) :
    (n:ℝ) - vol q s < (m:ℝ)/((b+1:ℕ):ℝ) ↔ q^(n*(b+1)) < s^(b+1) * q^m := by
  have hq0 : 0 < q := by omega
  have hb : (0:ℝ) < ((b+1:ℕ):ℝ) := by positivity
  rw [← not_le,← not_le (a:=s^(b+1)*q^m),not_iff_not,
    ← vol_le_vol hq (by positivity) (by positivity),vol_prod _ (by positivity) (by positivity),
    vol_pow,vol_pow,vol_pow,vol_self hq,div_le_iff₀ hb]
  push_cast
  constructor <;> intro h <;> nlinarith

theorem correct (e : G.D ≃ Fin n) :
    (∃ w, Checks (ordinary G e) m b w) ↔ ∃ s < (m:ℝ)/((b+1:ℕ):ℝ), G.atMost s := by
  have hn : Fintype.card G.D = n := (Fintype.card_congr e).trans (Fintype.card_fin n)
  constructor
  · rintro ⟨⟨q,l⟩,hq,hl,hw,hd,hc⟩
    dsimp only at hq hl hw hd hc
    let word (x : List ℕ) (i : G.D) : Fin q := ⟨x.getD (e i) 0 % q,Nat.mod_lt _ (by omega)⟩
    have letter (x) (hx : x ∈ l) (i) : (word x i).val = x.getD (e i) 0 :=
      Nat.mod_eq_of_lt ((hw x hx).2 _ (List.mem_range.mpr (e i).isLt))
    let s : Finset (G.D → Fin q) := l.toFinset.image word
    have hs : #s = l.dedup.length := by
      rw [card_image_of_injOn,List.card_toFinset]
      intro x hx y hy he
      have hx := List.mem_toFinset.mp hx
      have hy := List.mem_toFinset.mp hy
      apply List.ext_getElem ((hw x hx).1.trans (hw y hy).1.symm)
      intro i h1 h2
      have hi : i < n := h1.trans_eq (hw x hx).1
      have h := congrArg Fin.val (congrFun he (e.symm ⟨i,hi⟩))
      rw [letter x hx,letter y hy] at h
      simpa [List.getD_eq_getElem?_getD,h1,h2] using h
    have pos : 0 < #s := by
      rw [hs]
      obtain ⟨x,hx⟩ := List.exists_mem_of_length_pos hl
      exact List.length_pos_of_mem (List.mem_dedup.mpr hx)
    refine ⟨(n:ℝ) - vol q #s,(cost hq pos).mpr (hs ▸ hc),?_⟩
    apply Possible.broadcast
    intro ε he
    refine ⟨Fin q,inferInstance,s,by simpa using hq,card_pos.mp pos,?_,?_⟩
    · rintro i J _ hJ x hx y hy hk
      change J = G.miss i at hJ
      subst J
      obtain ⟨x,hx',rfl⟩ := mem_image.mp hx
      obtain ⟨y,hy',rfl⟩ := mem_image.mp hy
      have hx := List.mem_toFinset.mp hx'
      have hy := List.mem_toFinset.mp hy'
      apply Fin.val_injective
      rw [letter x hx,letter y hy]
      apply hd x hx y hy _ (List.mem_range.mpr (e i).isLt)
      intro j hj ha
      obtain ⟨j,rfl⟩ : ∃ z : G.D, (e z).val = j := ⟨e.symm ⟨j,List.mem_range.mp hj⟩,by simp⟩
      have h := look_eq.mp hk j ((known_arc e i j).mp ha)
      rw [← letter x hx,← letter y hy,h]
    rw [hn,Fintype.card_fin]
    linarith
  rintro ⟨r,hr,h⟩
  obtain ⟨Q,fq,s,hq,hs,hg,hv⟩ := h.possible (((m:ℝ)/((b+1:ℕ):ℝ)-r)/2) (by linarith)
  let g := Fintype.equivFin Q
  let list (x : G.D → Q) : List ℕ := List.ofFn fun i : Fin n => (g (x (e.symm i))).val
  have read (x) (i : G.D) : (list x).getD (e i) 0 = (g (x i)).val := by
    simp [list,List.getD_eq_getElem?_getD]
  have inj : Function.Injective list := by
    intro x y he
    funext i
    apply g.injective
    apply Fin.val_injective
    rw [← read,← read,he]
  let l := (s.image list).toList
  have hl : l.dedup.length = #s := by
    rw [(nodup_toList _).dedup,length_toList,card_image_of_injective _ inj]
  have mem {x} (hx : x ∈ l) : ∃ y ∈ s, list y = x := mem_image.mp (mem_toList.mp hx)
  refine ⟨(Fintype.card Q,l),hq,?_,?_,?_,?_⟩
  · dsimp only
    rw [length_toList,card_image_of_injective _ inj]
    exact card_pos.mpr hs
  · rintro _ hx
    obtain ⟨x,_,rfl⟩ := mem hx
    refine ⟨by simp [list,ordinary,matrix],?_⟩
    intro i hi
    obtain ⟨i,rfl⟩ : ∃ z : G.D, (e z).val = i := ⟨e.symm ⟨i,List.mem_range.mp hi⟩,by simp⟩
    rw [read]
    exact (g (x i)).isLt
  · rintro _ hx _ hy i hi ha
    obtain ⟨x,hx',rfl⟩ := mem hx
    obtain ⟨y,hy',rfl⟩ := mem hy
    obtain ⟨i,rfl⟩ : ∃ z : G.D, (e z).val = i := ⟨e.symm ⟨i,List.mem_range.mp hi⟩,by simp⟩
    rw [read,read]
    have h := hg i (G.miss i) (G.loop i) rfl x hx' y hy' (look_eq.mpr fun j hj => ?_)
    · rw [h]
    have h' := ha _ (List.mem_range.mpr (e j).isLt) ((known_arc e i j).mpr hj)
    rw [read,read] at h'
    exact g.injective (Fin.val_injective h')
  change _^(n*(b+1)) < l.dedup.length^(b+1)*_^m
  rw [hl]
  apply (cost hq (card_pos.mpr hs)).mp
  rw [hn] at hv
  linarith

end
end RateCut.Cert.Words
