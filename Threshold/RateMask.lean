import Threshold.RateClones
import Threshold.RateTables

/-! Decoding in the random-table construction from AN §5.6. -/

namespace RateCut
open Finset Function
open scoped Classical
noncomputable section

namespace Clones
variable {I Q Z : Type} [Fintype I] [AddCommGroup Q] [AddCommGroup Z] {k : ℕ}
    {G : Game I}

def aggregate (x : Pos I k → Q) (i : I) := ∑ J : Set I, x (cl i J)
def addr (x : Pos I k → Q) (i : I) : I × (Fin k → Q) := (i,fun a => x (key i a))

def masked (F : (I → Q) → Z) (f : I × (Fin k → Q) → Z) (x : Pos I k → Q) :=
  F (aggregate x) + ∑ i, f (addr x i)

def Safe (F : (I → Q) → Z) (f : I × (Fin k → Q) → Z) (x : Pos I k → Q) :=
  ∀ (i : I) (a : Fin k → Q) (b : Q),
    f (addr x i) - f (i,a) = F (update (aggregate x) i b) - F (aggregate x) →
      addr x i = (i,a)

lemma key_decode {F : (I → Q) → Z} {f : I × (Fin k → Q) → Z}
    {x y : Pos I k → Q} {i : I} (a : Fin k)
    (hs : Safe F f x) (he : masked F f x = masked F f y)
    (hx : ∀ p : Pos I k, p.1 ≠ i → x p = y p) :
    x (key i a) = y (key i a) := by
  have ho : update (aggregate x) i (aggregate y i) = aggregate y := by
    ext j
    by_cases h : j = i
    · subst j; simp
    rw [update_of_ne h]
    exact sum_congr rfl fun J _ => hx (cl j J) h
  have ht : ∑ j ∈ univ.erase i, f (addr x j) = ∑ j ∈ univ.erase i, f (addr y j) := by
    apply sum_congr rfl
    intro j hj
    have e : addr x j = addr y j :=
      Prod.ext rfl (funext fun t => hx (key j t) (mem_erase.mp hj).1)
    rw [e]
  have hc : addr x i = addr y i := by
    apply hs i (addr y i).2 (aggregate y i)
    rw [ho]
    unfold masked at he
    rw [← add_sum_erase _ _ (mem_univ i),← add_sum_erase _ (fun j => f (addr y j)) (mem_univ i),
        ht] at he
    change f (addr x i) - f (addr y i) = _
    linear_combination (norm:=abel) he
  exact congrFun (congrArg Prod.snd hc) a

lemma copy_decode {F : (I → Q) → Z} {f : I × (Fin k → Q) → Z}
    {x y : Pos I k → Q} {i : I} {J : Set I} (hG : Proper G) (hf : Valid G F)
    (he : masked F f x = masked F f y)
    (hx : Apart (insert (cl i J) (miss G k (cl i J))) x y) :
    x (cl i J) = y (cl i J) := by
  have ha : ∀ j, addr x j = addr y j := by
    intro j
    refine Prod.ext rfl ?_
    ext b
    apply hx (key j b)
    rw [show miss G k (cl i J) = (if i ∉ J ∧ G i J then bundle J else ∅) from rfl]
    split <;> simp [key,cl,bundle]
  have hh : F (aggregate x) = F (aggregate y) := by
    unfold masked at he
    simp_rw [ha] at he
    exact add_right_cancel he
  have hd : aggregate x i = aggregate y i := by
    by_cases hj : i ∉ J ∧ G i J
    · apply validAt hf hj.1 hj.2 hh
      intro j hj'
      apply sum_congr rfl
      intro L _
      apply hx (cl j L)
      rw [show miss G k (cl i J) = bundle J by simp [cl,miss,hj.1,hj.2]]
      simp only [Set.mem_insert_iff,cl_bundle]
      rintro (heq|hm)
      · exact hj' (.inl (congrArg Prod.fst heq))
      exact hj' (.inr hm)
    obtain ⟨D,hiD,hD⟩ := hG i
    apply validAt hf hiD hD hh
    intro j hj'
    apply sum_congr rfl
    intro L _
    apply hx (cl j L)
    have h0 : miss G k (cl i J) = ∅ := by simp only [cl,miss,ite_eq_right_iff]; tauto
    rw [h0]
    simp only [Set.mem_insert_iff,Set.notMem_empty,or_false]
    exact fun e => hj' (.inl (congrArg Prod.fst e))
  have hm : ∑ L ∈ univ.erase J, x (cl i L) = ∑ L ∈ univ.erase J, y (cl i L) := by
    apply sum_congr rfl
    intro L hL
    apply hx (cl i L)
    rw [show miss G k (cl i J) = (if i ∉ J ∧ G i J then bundle J else ∅) from rfl]
    split
    · rename_i h
      simp [bundle,cl,h.1,(mem_erase.mp hL).1]
    simp [cl,(mem_erase.mp hL).1]
  unfold aggregate at hd
  rw [← add_sum_erase _ _ (mem_univ J),← add_sum_erase _ (fun j => y (cl i j)) (mem_univ J),
    hm] at hd
  exact add_right_cancel hd

lemma mask_store {F : (I → Q) → Z} {f : I × (Fin k → Q) → Z}
    {s : Finset (Pos I k → Q)} {w : Pos I k → Q}
    (hG : Proper G) (hf : Valid G F) (hs : ∀ x ∈ s, Safe F f x) :
    Store (game G k) (cell s (masked F f) w) := by
  rintro p J _ (hp : J = miss G k p) x hx y hy he
  subst J
  obtain ⟨hx,heq⟩ := cell_iff.mp hx
  have hm := heq.trans (cell_iff.mp hy).2.symm
  rcases p with ⟨i,J|a⟩
  · exact copy_decode (i:=i) (J:=J) hG hf hm (look_eq.mp he)
  apply key_decode (i:=i) a (hs _ hx) hm
  intro p hp
  exact look_eq.mp he p (by simp [miss,row,key]; grind)

lemma mask_large [Fintype Z] [Fintype Q] {F : (I → Q) → Z}
    (hG : Proper G) (hf : Valid G F)
    (bound : 2 * Fintype.card I * (Fintype.card Q)^(k+1) ≤ Fintype.card Z) :
    ∃ s : Finset (Pos I k → Q), Store (game G k) s ∧ s.Nonempty ∧
      (Fintype.card Q)^Fintype.card (Pos I k) ≤ (2 * Fintype.card Z) * #s := by
  let B := I × (Fin k → Q) × Q
  let u (x : Pos I k → Q) (b : B) := addr x b.1
  let v (_x : Pos I k → Q) (b : B) := (b.1,b.2.1)
  let c (x : Pos I k → Q) (b : B) :=
    F (update (aggregate x) b.1 b.2.2) - F (aggregate x)
  have hb : 2 * Fintype.card B ≤ Fintype.card Z := by
    simpa only [B,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,pow_succ,mul_assoc] using bound
  obtain ⟨f,t,ht,he⟩ := tables u v c hb
  have hn : t.Nonempty := by
    have h' := Fintype.card_pos (α:=Pos I k → Q)
    apply card_pos.mp
    omega
  have hh (x) (hx : x ∈ t) : Safe F f x := fun i a b => he x hx (i,a,b)
  obtain ⟨w,hw,hg⟩ := getLarge hn (masked F f)
  refine ⟨cell t (masked F f) w,mask_store hG hf hh,⟨w,cell_iff.mpr ⟨hw,rfl⟩⟩,?_⟩
  rw [← Fintype.card_fun,mul_assoc]
  exact ht.trans (Nat.mul_le_mul_left _ hg)

end Clones

end
end RateCut
