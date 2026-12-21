import Threshold.RateStorage
import Threshold.RateThin

/-! Turning small lists for each request into exact recoveries on a smaller alphabet. -/

namespace RateCut
open Finset Function
open scoped Classical
noncomputable section

variable {I Q Y Z : Type}
section
variable [Fintype I]

def opts (s : Finset (I → Q)) (i : I) (J : Set I) (x : I → Q) :=
  (cell s (look (insert i J)ᶜ) x).image (fun y => y i)

def alts (G : Game I) (s : Finset (I → Q)) (i : I) (x : I → Q) :=
  (univ.filter fun J => i ∉ J ∧ G i J).biUnion fun J => opts s i J x

lemma alts_small {G : Game I} {s : Finset (I → Q)} {i : I} {x : I → Q}
    {b : ℕ} (h : ∀ J, i ∉ J → G i J →
      2 * Fintype.card (Set I) * #(opts s i J x) ≤ b) :
    2 * #(alts G s i x) ≤ b := by
  let U := univ.filter fun J => i ∉ J ∧ G i J
  have hu : 0 < Fintype.card (Set I) := Fintype.card_pos
  apply Nat.le_of_mul_le_mul_left _ hu
  calc
    _ ≤ Fintype.card (Set I) * (2 * ∑ J ∈ U, #(opts s i J x)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ card_biUnion_le)
    _ = ∑ J ∈ U, 2 * Fintype.card (Set I) * #(opts s i J x) := by
      rw [← Finset.mul_sum]
      ring
    _ ≤ ∑ _ ∈ U, b := sum_le_sum fun J hJ => h J (mem_filter.mp hJ).2.1 (mem_filter.mp hJ).2.2
    _ ≤ _ := by rw [sum_const,smul_eq_mul]; exact Nat.mul_le_mul_right _ (card_le_univ _)

lemma alphabet [Fintype Y] [Fintype Z] [Nonempty Z] {G : Game I} (e : Q ≃ Y × Z)
    (s : Finset (I → Q)) (h : ∀ x ∈ s, ∀ i J, i ∉ J → G i J →
      2 * Fintype.card (Set I) * #(opts s i J x) ≤ Fintype.card Z) :
    ∃ t : Finset (I → Y), Store G t ∧
      #s ≤ (2 * Fintype.card Z) ^ Fintype.card I * #t := by
  let v (x : I → Q) (i : I) := e (x i)
  let b (i : I) (x : I → Q) := (alts G s i x).image e
  have hb (i : I) (x : I → Q) (hx : x ∈ s) : 2 * #(b i x) ≤ Fintype.card Z :=
    (Nat.mul_le_mul_left _ card_image_le).trans (alts_small (h x hx i))
  obtain ⟨r,hr,hm,he⟩ := thinAll s v b hb univ
  let p (x : I → Q) (i : I) := (v x i).1
  have hp : ∀ x ∈ r, ∀ y ∈ r, ∀ i, p x i = p y i → x i = y i :=
    fun x hx y hy i hh => e.injective (he i (mem_univ _) _ hx _ hy (.inl hh))
  refine ⟨r.image p,?_,?_⟩
  · intro i J hi hg x hxx y hyy hxy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hxx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hyy
    have hx' : look (insert i J)ᶜ y = look (insert i J)ᶜ x :=
      look_eq.mpr fun j hj => hp y hy x hx j (look_eq.mp hxy.symm j hj)
    have ht : y i ∈ opts s i J x := mem_image_of_mem _ (cell_iff.mpr ⟨hr hy,hx'⟩)
    have hm' : y i ∈ alts G s i x :=
      mem_biUnion.mpr ⟨J,mem_filter.mpr ⟨mem_univ _,hi,hg⟩,ht⟩
    exact congrArg Prod.fst (he i (mem_univ _) x hx y hy (.inr (mem_image_of_mem e hm')))
  rw [card_image_iff.mpr (show Set.InjOn p ↑r from fun x hx y hy hh =>
    funext fun i => hp x hx y hy i (congrFun hh i))]
  simpa only [card_univ] using hm

end
variable {D : Type} 
def part (ι : I → D) (s : Finset (D → Q)) (K : Set D) (x : D → Q) :=
  (cell s (look K) x).image fun y => y ∘ ι

lemma part_size (ι : I → D) (s : Finset (D → Q)) (K : Set D) (x : D → Q) :
    size (cell s (look K) x) (Set.range ι) ≤ #(part ι s K x) := by
  apply imageOrder
  intro a _ b _ h
  apply look_eq.mpr
  rintro _ ⟨i,rfl⟩
  exact congrFun h i

lemma part_opts (ι : I → D) (s : Finset (D → Q)) (K : Set D) (x : D → Q)
    (i : I) (J : Set I) (a : D → Q) (ha : a ∈ cell s (look K) x) :
    #(opts (part ι s K x) i J (a ∘ ι)) ≤
      size (cell s (look (K ∪ ι '' (insert i J)ᶜ)) a) {ι i} := by
  let S := cell s (look (K ∪ ι '' (insert i J)ᶜ)) a
  have he : opts (part ι s K x) i J (a ∘ ι) ⊆ S.image fun y => y (ι i) := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    obtain ⟨hyp,hey⟩ := cell_iff.mp hy
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hyp
    obtain ⟨hws,hwk⟩ := cell_iff.mp hw
    refine mem_image.mpr ⟨w,cell_iff.mpr ⟨hws,look_eq.mpr ?_⟩,rfl⟩
    rintro j (hj|⟨l,hl,rfl⟩)
    · exact look_eq.mp (hwk.trans (cell_iff.mp ha).2.symm) j hj
    exact look_eq.mp hey l hl
  refine (card_le_card he).trans ?_
  exact imageOrder (u:=look {ι i}) (fun _ _ _ _ h => look_eq.mp h _ rfl)

lemma part_log [Fintype Q] {s : Finset (D → Q)} (ι : I → D) (K : Set D)
    {x : D → Q} (hx : x ∈ s) :
    vol (Fintype.card Q) (size (cell s (look K) x) (Set.range ι)) ≤
      vol (Fintype.card Q) #(part ι s K x) := by
  exact vol_mono (size_pos ⟨x,cell_iff.mpr ⟨hx,rfl⟩⟩ _) (part_size ..)

lemma part_list [Fintype Q] {s : Finset (D → Q)} (ι : I → D) (K : Set D)
    {x : D → Q} {r} (hr : 0 < r) (hs : s.Nonempty) (reg : Regular s r)
    (i : I) (J : Set I) (w : I → Q) (hw : w ∈ part ι s K x) :
    let L := K ∪ ι '' (insert i J)ᶜ
    0 < #(opts (part ι s K x) i J w) ∧
      vol (Fintype.card Q) #(opts (part ι s K x) i J w) + H s L ≤
        vol (Fintype.card Q) r + H s (L ∪ {ι i}) := by
  have hp : 0 < #(opts (part ι s K x) i J w) :=
    card_pos.mpr ⟨w i, mem_image_of_mem _ (cell_iff.mpr ⟨hw,rfl⟩)⟩
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hw
  exact ⟨hp,(add_le_add_left (vol_mono hp (part_opts ι s K x i J a ha)) _).trans
    (H_list hr hs reg _ _ (cell_iff.mp ha).1)⟩

end
end RateCut
