import Threshold.RankUniform

/-! Incidence splitting with an arbitrary order of the missing neighbours at every vertex.
    `Threshold.RatePorts` uses a chosen order. Every statement about the split graph
    holds for each order, so an order read from an adjacency matrix can be used. -/

namespace RateCut
open Finset Function
open scoped Classical
noncomputable section

namespace Links
open Ports Ports.Label
variable {G : Graph}

/-- One order of the missing neighbours for each vertex. -/
abbrev Order (G : Graph) := ∀ i : G.D, G.miss i ≃ Fin (Fintype.card (G.miss i))

variable (o : Order G)
def attach (e : Edge G) : Node G := ⟨e.1,(o e.1 e.2).castSucc⟩

lemma distinct : Injective (attach o) := by
  rintro ⟨i,j⟩ ⟨k,l⟩ h
  obtain ⟨rfl,he⟩ := Sigma.mk.inj h
  exact congrArg (Sigma.mk i) ((o i).injective (Fin.castSucc_injective _ (eq_of_heq he)))

variable (s : Sym G)
def ext (k : Node G) : Set (Node G) :=
  {l | ∃ e, k = attach o e ∧ l = attach o (reverse s e)}

lemma ext_rev {k l : Node G} (h : l ∈ ext o s k) : k ∈ ext o s l := by
  obtain ⟨e,rfl,rfl⟩ := h
  exact ⟨reverse s e,rfl,rfl⟩

lemma ext_ne (k : Node G) : k ∉ ext o s k := by
  rintro ⟨e,rfl,h⟩
  have he : e.1 = e.2.val := congrArg Sigma.fst (distinct o h)
  apply G.loop e.1
  exact (show ∀ a : G.D, a = e.2.val → a ∈ G.miss e.1 from by
    rintro _ rfl; exact e.2.property) _ he

lemma ext_small (k : Node G) : (ext o s k).ncard ≤ 1 := by
  apply Set.ncard_le_one_iff_subsingleton.mpr
  rintro _ ⟨e,rfl,rfl⟩ _ ⟨d,h,rfl⟩
  rw [distinct o h]

def miss : At G → Set (At G)
  | (k,main) => pair k ∪ pair (pred k)
  | (k,leaf) => pair k ∪ l '' ext o s k
  | (k,pin b) => insert (p k (!b)) (line k)

lemma off (t : At G) : t ∉ miss o s t := by
  rcases t with ⟨k,_|_|b⟩ <;> simp [miss,pair,line,m,l,p,ext_ne]

def graph : Graph where
  D := At G
  miss := miss o s
  loop := off o s

lemma hits (k : Node G) {z} (hz : z ∈ line k) : pair k ⊆ miss o s z := by
  rcases hz with rfl | rfl | hz
  · exact Set.subset_union_left
  · simp [m,miss]
  rw [Set.mem_singleton_iff.mp hz]
  exact Set.subset_union_left

lemma opposite (k : Node G) {z} (hz : z ∈ pair k) : line k ⊆ miss o s z := by
  rcases hz with rfl | hz
  · exact Set.subset_insert ..
  rw [Set.mem_singleton_iff.mp hz]
  exact Set.subset_insert ..

theorem symm : Sym (graph o s) := by
  rintro a ⟨k,_|_|b⟩ h
  · rcases h with h|h
    · exact opposite o s k h (.inl rfl)
    exact opposite o s (pred k) h (by simp [line,m,l])
  · rcases h with h|⟨j,hj,rfl⟩
    · exact opposite o s k h (by simp [line,m,l])
    exact .inr ⟨k,ext_rev o s hj,rfl⟩
  rcases h with rfl | h
  · change p k b ∈ insert (p k (!(!b))) (line k)
    rw [Bool.not_not]; exact .inl rfl
  exact hits o s k h (by cases b <;> simp [pair,p])

theorem four : ∀ z, ((graph o s).miss z).ncard ≤ 4 := by
  have hp (k : Node G) : (pair k).ncard ≤ 2 :=
    (Set.ncard_insert_le _ _).trans (by simp)
  rintro ⟨k,_|_|b⟩
  · exact (Set.ncard_union_le ..).trans (Nat.add_le_add (hp _) (hp _))
  · exact (Set.ncard_union_le ..).trans ((Nat.add_le_add (hp _)
      ((Set.ncard_image_le (Set.toFinite _)).trans (ext_small o s k))).trans (by decide))
  change (insert (p k (!b)) (line k)).ncard ≤ 4
  exact (Set.ncard_insert_le _ _).trans (Nat.add_le_add_right
    ((Set.ncard_insert_le _ _).trans (Nat.add_le_add_right
      ((Set.ncard_insert_le _ _).trans (by rw [Set.ncard_singleton])) _)) _)

theorem covered : (graph o s).Covered 3 := by
  intro i
  have hex : ∃ (k : Node G) (z : At G), z ∈ line k ∧
      i ∈ ({p k true,p k false,z} : Set (At G)) := by
    change At G at i
    rcases i with ⟨k,_|_|b⟩
    · exact ⟨k,m k,.inl rfl,.inr (.inr rfl)⟩
    · exact ⟨k,l k,.inr (.inr rfl),.inr (.inr rfl)⟩
    cases b
    · exact ⟨k,m k,.inl rfl,.inr (.inl rfl)⟩
    exact ⟨k,m k,.inl rfl,.inl rfl⟩
  obtain ⟨k,z,hz,hi⟩ := hex
  refine ⟨{p k true,p k false,z},hi,?_,?_⟩
  · have hu : p k true ≠ z := fun e => off o s _ (e ▸ hits o s k hz (.inl rfl))
    have hv : p k false ≠ z := fun e => off o s _ (e ▸ hits o s k hz (.inr rfl))
    change ({p k true,p k false,z} : Set (At G)).ncard = 3
    rw [Set.ncard_insert_of_notMem (by simp [hu,show p k true ≠ p k false by simp [p]]),
      Set.ncard_insert_of_notMem (by simp [hv])]
    simp
  change ∀ x ∈ ({p k true,p k false,z} : Set (At G)),
    ∀ y ∈ ({p k true,p k false,z} : Set (At G)), y ≠ x → y ∈ miss o s x
  rintro _ (rfl|rfl|rfl) _ (rfl|rfl|rfl) hne
  · exact False.elim (hne rfl)
  · exact .inl rfl
  · exact .inr hz
  · exact .inl rfl
  · exact False.elim (hne rfl)
  · exact .inr hz
  · exact hits o s k hz (.inl rfl)
  · exact hits o s k hz (.inr rfl)
  exact False.elim (hne rfl)

/-! Recovering every old request at threshold three. -/

variable {o s} {f : Box (At G) 3}

def Same (o : Order G) (s : Sym G) (f : Box (At G) 3) (u v : At G) : Prop :=
  (∀ T, f.g (insert u T) = f.g (insert v T)) ∧
  (∀ T, f.g (miss o s u ∪ T) = f.g (miss o s v ∪ T))

lemma Same.trans {u v w} (h : Same o s f u v) (d : Same o s f v w) : Same o s f u w :=
  ⟨fun t => (h.1 t).trans (d.1 t),fun t => (h.2 t).trans (d.2 t)⟩

section Limit
variable (h : Bound3 f (miss o s))
include h

lemma pin_rank (k : Node G) : f.g (pair k) = 2 :=
  h.pair (i:=p k true) (j:=p k false) (.inl rfl)

lemma line_bound (k : Node G) : f.g (line k) ≤ 1 := by
  have ht : f.g (insert (p k false) (line k)) ≤ 2 := h.plane (p k true)
  have hi : line k ⊆ miss o s (p k false) := Set.subset_insert ..
  linarith [f.lower (h _) hi]

lemma same_link (k : Node G) {x y} (hx : x ∈ line k) (hy : y ∈ line k) :
    Same o s f x y := by
  have ht (z) (hz : z ∈ line k) T : f.g (insert z T) = f.g (line k ∪ T) := by
    have hs := Set.singleton_subset_iff.mpr hz
    have he := le_antisymm (f.mono hs) ((line_bound h _).trans (h.one z).ge)
    simpa using Box.same_span hs he T
  have hn (z) (hz : z ∈ line k) T : f.g (pair k ∪ T) = f.g (miss o s z ∪ T) := by
    have hs := hits o s k hz
    exact Box.same_span hs (le_antisymm (f.mono hs)
      ((h.plane z).trans (pin_rank h k).ge)) T
  exact ⟨fun t => (ht x hx t).trans (ht y hy t).symm,
    fun t => (hn x hx t).symm.trans (hn y hy t)⟩

lemma propagate (k : Node G) : Same o s f (old k.1) (l k) := by
  have h0 : ∀ j : Node G, Same o s f (old j.1) (m j) := by
    apply path
    · exact fun _ => ⟨fun _ => rfl,fun _ => rfl⟩
    intro j hj
    exact hj.trans (same_link h j (.inl rfl) (.inr (.inl rfl)))
  exact (h0 k).trans (same_link h k (.inl rfl) (.inr (.inr rfl)))

lemma crosses {i j : G.D} (hj : j ∈ G.miss i) :
    f.g (insert (old j) (miss o s (old i))) = f.g (miss o s (old i)) := by
  let e : Edge G := ⟨i,⟨j,hj⟩⟩
  let u := l (attach o e)
  let v := l (attach o (reverse s e))
  have hi : Same o s f (old i) u := propagate h (attach o e)
  have ht : Same o s f (old j) v := propagate h (attach o (reverse s e))
  have he : v ∈ miss o s u := .inr ⟨attach o (reverse s e),⟨e,rfl,rfl⟩,rfl⟩
  have ha := hi.2 {v}
  have hb := hi.2 ∅
  rw [Set.union_singleton,Set.union_singleton,Set.insert_eq_of_mem he] at ha
  simp only [Set.union_empty] at hb
  rw [ht.1,ha,hb]

lemma descent (i : G.D) :
    f.g (insert (old i) (old '' G.miss i)) = f.g (old '' G.miss i) + 1 := by
  let A := miss o s (old i)
  let B := old '' G.miss i
  have ht : f.g (A ∪ B) = f.g A := by
    apply Box.all_span
    rintro _ ⟨j,hj,rfl⟩
    exact crosses h hj
  have he : f.g (insert (old i) (A ∪ B)) = f.g (A ∪ B) + 1 := by
    rw [ht]
    exact le_antisymm (by rw [← ht]; exact f.add ..)
      ((h _).ge.trans (f.mono (Set.insert_subset_insert Set.subset_union_left)))
  exact f.lower he Set.subset_union_right
end Limit

variable (o s)
theorem down (q : (graph o s).atMost 3) : G.atMost 3 := by
  refine (contract (G:=single G.miss) (P:=single (miss o s)) (r:=3) (ι:=old)
    inj (T:=∅) (by simp) (k:=3) (by norm_num)
    (e:=1) zero_lt_one le_rfl ?_ q.possible).broadcast
  intro f hf
  constructor
  · simp only [f.zero,zero_add,one_mul]
    exact f.cap _
  rintro i J _ (rfl : J = G.miss i)
  simp only [Set.empty_union]
  exact (descent (Bound3.of_graph (G:=graph o s) hf) i).ge

theorem extract {Ω : Type 1} {κ : Ω → Type} [∀ a, Field (κ a)]
    (q : Block.Family κ (graph o s).board.game 3) : Block.Family κ G.board.game 3 := by
  refine Block.unit (T:=∅) (ι:=old (G:=G)) (by norm_num) G.board.ok ?_ q
  intro b hb
  constructor
  · simp only [b.zero,zero_add,one_mul]
    exact b.cap _
  rintro i J _ (rfl : J = G.miss i)
  simp only [Set.empty_union]
  exact (descent (Bound3.of_graph (G:=graph o s) hb) i).ge

/-! The splitting keeps the lengths of linear codes at or above three. -/
section Linear
open Frames3
variable {K I N : Type} [Field K] [Fintype N] [Fintype I] [DecidableEq I]

lemma clear (A : G.D → Chart N I K)
    (hide : ∀ i j, j ∈ G.miss i → (A i).d * (A j).b = 0)
    (z w : At G) (hw : w ∈ miss o s z) : Pin.row A z * Pin.col A w = 0 := by
  rcases z with ⟨k,_|_|b⟩
  · simp only [miss,pair,Set.mem_union,Set.mem_insert_iff,Set.mem_singleton_iff] at hw
    rcases hw with (rfl|rfl)|(rfl|rfl) <;> simp [Pin.row,Pin.col,p,pred,Chart.dp,Chart.dq]
  · rcases hw with h|⟨j,⟨e,hk,hj⟩,rfl⟩
    · simp only [pair,Set.mem_insert_iff,Set.mem_singleton_iff] at h
      rcases h with rfl|rfl <;> simp [Pin.row,Pin.col,p,Chart.dp,Chart.dq]
    rw [hk,hj]
    exact hide _ _ e.2.property
  simp only [miss,line,Set.mem_insert_iff,Set.mem_singleton_iff] at hw
  rcases hw with rfl|rfl|rfl|rfl <;> cases b <;>
    simp [p,m,l,Pin.row,Pin.col,succ,Chart.lq,Chart.mp,Chart.lb,Chart.mb]

theorem split (E : Fitting G N I K) (hc : 3*Fintype.card I ≤ Fintype.card N) :
    Nonempty (Fitting (graph o s) N I K) := by
  let D (i) := (E.row i*E.col i)⁻¹ * E.row i
  have hd (i) : D i * E.col i = 1 := by
    unfold D
    rw [Matrix.mul_assoc]
    exact Matrix.nonsing_inv_mul _ (E.self i)
  choose A hb hD using fun i => more _ _ (hd i) hc
  have hh (i j) (h : j ∈ G.miss i) : (A i).d * (A j).b = 0 := by
    rw [hD,hb]
    unfold D
    rw [Matrix.mul_assoc,E.zero i j h,Matrix.mul_zero]
  exact ⟨Pin.col A,Pin.row A,fun i : At G => by rw [Pin.self]; simp,clear o s A hh⟩
end Linear

end Links
end
end RateCut
