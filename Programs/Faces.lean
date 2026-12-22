import Programs.Space

/-! Joints, edges and faces in a closed space. A face is a triangle of edges of rank two. Three
    faces at a common joint force the fourth, and two edges at a joint have a unique product. -/

namespace RateCut.Force
open Finset
open scoped Classical
noncomputable section

namespace Space
variable (X : Space)

/-- The set `A` determines the observation `v`. -/
def Cl (A : Finset ℕ) (v : ℕ) : Prop := X.F (insert v A) ≤ X.F A

variable {X} {A B T U : Finset ℕ} {v : ℕ}

lemma Cl.mem (h : v ∈ A) : X.Cl A v := by
  unfold Cl
  rw [insert_eq_of_mem h]

lemma absorb (h : ∀ b ∈ B, X.Cl A b) : X.F (A ∪ B) ≤ X.F A := by
  induction B using Finset.induction_on with
  | empty => simp
  | @insert b B _ ih =>
    have h1 := ih fun c hc => h c (mem_insert_of_mem hc)
    have h2 : X.F (insert b A) ≤ X.F A := h b (mem_insert_self ..)
    have h3 := X.sub (insert b A) (A ∪ B)
    have h4 : X.F (A ∪ insert b B) ≤ X.F (insert b A ∪ (A ∪ B)) := X.mono (by grind)
    have h5 : X.F A ≤ X.F (insert b A ∩ (A ∪ B)) := X.mono (by grind)
    linarith

lemma rank_le (h : ∀ b ∈ B, X.Cl A b) : X.F B ≤ X.F A :=
  (X.mono subset_union_right).trans (absorb h)

lemma Cl.mono (h : X.Cl A v) (hab : A ⊆ B) : X.Cl B v := by
  have h1 := X.sub (insert v A) B
  have h2 : X.F (insert v B) ≤ X.F (insert v A ∪ B) := X.mono (by grind)
  have h3 : X.F A ≤ X.F (insert v A ∩ B) := X.mono (by grind)
  unfold Cl at h ⊢
  linarith

lemma cut (h : ∀ b ∈ B, X.Cl A b) (hv : X.Cl B v) : X.Cl A v := by
  have h1 := absorb h
  have h2 : X.Cl (A ∪ B) v := hv.mono subset_union_right
  have h3 : X.F (insert v A) ≤ X.F (insert v (A ∪ B)) := X.mono (insert_subset_insert _
    subset_union_left)
  unfold Cl at h2 ⊢
  linarith

/-- Submodularity for closures. -/
lemma meet (hA : ∀ t ∈ T, X.Cl A t) (hB : ∀ t ∈ T, X.Cl B t) (hU : ∀ u ∈ U, X.Cl (A ∪ B) u) :
    X.F U + X.F T ≤ X.F A + X.F B := by
  have h1 := X.sub (A ∪ T) (B ∪ T)
  have h2 := absorb hA
  have h3 := absorb hB
  have h4 := rank_le hU
  have h5 : X.F (A ∪ B) ≤ X.F (A ∪ T ∪ (B ∪ T)) := X.mono (by grind)
  have h6 : X.F T ≤ X.F ((A ∪ T) ∩ (B ∪ T)) := X.mono (by grind)
  linarith

variable (X) in
lemma merge (A B : Finset ℕ) {U T : Finset ℕ} (hU : U ⊆ A ∪ B) (hT : T ⊆ A ∩ B) :
    X.F U + X.F T ≤ X.F A + X.F B :=
  (add_le_add (X.mono hU) (X.mono hT)).trans (X.sub A B)

variable (X) in
lemma join (A B : Finset ℕ) : X.F (A ∪ B) ≤ X.F A + X.F B := by
  have h := X.sub A B
  have h' := X.mono (empty_subset (A ∩ B))
  rw [X.empty] at h'
  linarith

variable (X) in
lemma add_one (v : ℕ) (A : Finset ℕ) : X.F (insert v A) ≤ X.F {v} + X.F A := by
  rw [insert_eq]
  exact X.join _ _

variable (X) in
lemma pair_le (a b : ℕ) : X.F {a,b} ≤ X.F {a} + X.F {b} := X.add_one a {b}

/-- A determined set of larger rank determines everything back. -/
lemma back (h : ∀ b ∈ B, X.Cl A b) (hr : X.F A ≤ X.F B) : ∀ a ∈ A, X.Cl B a := by
  intro a ha
  have h1 := absorb h
  have h2 : X.F (insert a B) ≤ X.F (A ∪ B) := X.mono (insert_subset (mem_union_left _ ha)
    subset_union_right)
  unfold Cl
  linarith

variable (X)

/-- Four independent unit joints. -/
structure Frame (U : Fin 4 → ℕ) : Prop where
  unit : ∀ i, X.F {U i} ≤ 1
  total : 4 ≤ X.F (univ.image U)

variable {X} {U : Fin 4 → ℕ}

lemma image_le (h : X.Frame U) (S : Finset (Fin 4)) : X.F (S.image U) ≤ #S := by
  induction S using Finset.induction_on with
  | empty => simp [X.empty]
  | @insert i S hi ih =>
    rw [image_insert,card_insert_of_notMem hi]
    push_cast
    linarith [X.add_one (U i) (S.image U),h.unit i]

lemma image_rank (h : X.Frame U) (S : Finset (Fin 4)) : X.F (S.image U) = #S := by
  apply le_antisymm (image_le h S)
  have h1 := X.join (S.image U) (Sᶜ.image U)
  rw [← image_union,union_compl] at h1
  have h2 := image_le h Sᶜ
  have h3 : (#S:ℝ) + #Sᶜ = 4 := by exact_mod_cast card_add_card_compl S
  linarith [h.total]

variable (h : X.Frame U) {i j k l : Fin 4}
include h

lemma one (i : Fin 4) : X.F {U i} = 1 := by simpa using image_rank h {i}

lemma two (hij : i ≠ j) : X.F {U i,U j} = 2 := by
  have := image_rank h {i,j}
  rw [card_pair hij] at this
  simpa [image_insert] using this

lemma three (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) : X.F {U i,U j,U k} = 3 := by
  have := image_rank h {i,j,k}
  rw [card_eq_three.mpr ⟨i,j,k,hij,hik,hjk,rfl⟩] at this
  simpa [image_insert] using this

lemma four (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    X.F {U i,U j,U k,U l} = 4 := by
  have hc : #({i,j,k,l}:Finset (Fin 4)) = 4 := by
    rw [card_insert_of_notMem (by simp [hij,hik,hil]),card_eq_three.mpr ⟨j,k,l,hjk,hjl,hkl,rfl⟩]
  have := image_rank h {i,j,k,l}
  rw [hc] at this
  simpa [image_insert] using this
omit h

variable (X U)

/-- A unit observation on the line of two joints that is independent of each of them. -/
structure Edge (i j : Fin 4) (p : ℕ) : Prop where
  unit : X.F {p} = 1
  on : X.Cl {U i,U j} p
  left : 2 ≤ X.F {U i,p}
  right : 2 ≤ X.F {U j,p}

/-- Three edges of a triangle in a common plane. The last edge joins the first and last joint. -/
structure Face (i j k : Fin 4) (p q r : ℕ) : Prop where
  ij : X.Edge U i j p
  jk : X.Edge U j k q
  ik : X.Edge U i k r
  plane : X.F {p,q,r} ≤ 2

/-- Two observations with the same content. -/
def Same (p q : ℕ) : Prop := X.F {p,q} ≤ 1

variable {X U} {p q r p' q' r' : ℕ}

lemma Edge.symm (e : X.Edge U i j p) : X.Edge U j i p :=
  ⟨e.unit,by rw [pair_comm]; exact e.on,e.right,e.left⟩

lemma Edge.pt (e : X.Edge U i j p) (hi : X.Cl A (U i)) (hj : X.Cl A (U j)) : X.Cl A p :=
  cut (B:={U i,U j}) (by simp [hi,hj]) e.on

lemma pair_two (h : X.Frame U) (i j : Fin 4) : X.F {U i,U j} ≤ 2 := by
  linarith [X.pair_le (U i) (U j),h.unit i,h.unit j]

lemma Edge.far (h : X.Frame U) (e : X.Edge U i j p) (hi : X.Cl A (U i)) (hp : X.Cl A p) :
    X.Cl A (U j) := by
  refine cut (B:={U i,p}) (by simp [hi,hp]) ?_
  exact back (A:={U i,U j}) (B:={U i,p})
    (by simp [e.on,Cl.mem (X:=X) (A:={U i,U j}) (v:=U i) (by simp)])
    ((pair_two h i j).trans e.left) _ (by simp)

lemma Edge.near (h : X.Frame U) (e : X.Edge U i j p) (hj : X.Cl A (U j)) (hp : X.Cl A p) :
    X.Cl A (U i) := e.symm.far h hj hp

lemma Edge.ne (h : X.Frame U) (e : X.Edge U i j p) : i ≠ j := by
  rintro rfl
  have h1 : X.F {U i,p} ≤ X.F {U i} := by
    apply rank_le
    have := e.on
    rw [pair_eq_singleton] at this
    simp [this,Cl.mem (X:=X) (A:={U i}) (v:=U i) (by simp)]
  linarith [e.left,h.unit i]

lemma perm3 (a b c : ℕ) : ({a,b,c}:Finset ℕ) = {a,c,b} ∧ ({a,b,c}:Finset ℕ) = {b,a,c} ∧
    ({a,b,c}:Finset ℕ) = {c,b,a} := by
  refine ⟨?_,?_,?_⟩ <;> (ext x; simp only [mem_insert,mem_singleton]; tauto)

lemma Face.swap (f : X.Face U i j k p q r) : X.Face U j i k p r q :=
  ⟨f.ij.symm,f.ik,f.jk,by rw [← (perm3 p q r).1]; exact f.plane⟩

lemma Face.turn (f : X.Face U i j k p q r) : X.Face U i k j r q p :=
  ⟨f.ik,f.jk.symm,f.ij,by rw [← (perm3 p q r).2.2]; exact f.plane⟩

section
variable (h : X.Frame U)
include h

lemma path_rank (e : X.Edge U i j p) (e' : X.Edge U j k q) (hik : i ≠ k) : 2 ≤ X.F {p,q} := by
  have h1 := three h (e.ne h) hik (e'.ne h)
  have hj : X.Cl (insert (U j) {p,q}) (U j) := Cl.mem (by simp)
  have hp : X.Cl (insert (U j) {p,q}) p := Cl.mem (by simp)
  have hq : X.Cl (insert (U j) {p,q}) q := Cl.mem (by simp)
  have h2 : X.F {U i,U j,U k} ≤ X.F (insert (U j) {p,q}) := by
    apply rank_le
    simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
    exact ⟨e.near h hj hp,hj,e'.far h hj hq⟩
  linarith [X.add_one (U j) {p,q},h.unit j]

lemma Face.third (f : X.Face U i j k p q r) (hp : X.Cl A p) (hq : X.Cl A q) : X.Cl A r := by
  refine cut (B:={p,q}) (by simp [hp,hq]) ?_
  unfold Cl
  refine le_trans ?_ (path_rank h f.ij f.jk (f.ik.ne h))
  refine le_trans (le_of_eq ?_) f.plane
  congr 1
  ext x
  simp only [mem_insert,mem_singleton]
  tauto

/-- Three faces at the joint `l` force the fourth face. -/
lemma fourth {a b c d : Fin 4} {ab bc ac sa sb sc : ℕ} (f : X.Face U a b d ab sb sa)
    (g : X.Face U b c d bc sc sb) (k : X.Face U a c d ac sc sa) : X.Face U a b c ab bc ac := by
  refine ⟨f.ij,g.ij,k.ij,?_⟩
  have m := meet (X:=X) (A:={U a,U b,U c}) (B:={sa,sb,sc}) (T:={ab,bc,ac})
    (U:={U a,U b,U c,U d}) ?_ ?_ ?_
  · have r1 := three h (f.ij.ne h) (k.ij.ne h) (g.ij.ne h)
    have r2 := four h (f.ij.ne h) (k.ij.ne h) (f.ik.ne h) (g.ij.ne h) (f.jk.ne h) (g.jk.ne h)
    have r3 : X.F {sa,sb,sc} ≤ 3 := by
      linarith [X.add_one sa {sb,sc},X.pair_le sb sc,f.ik.unit,f.jk.unit,g.jk.unit]
    linarith
  · have ha : X.Cl {U a,U b,U c} (U a) := Cl.mem (by simp)
    have hb : X.Cl {U a,U b,U c} (U b) := Cl.mem (by simp)
    have hc : X.Cl {U a,U b,U c} (U c) := Cl.mem (by simp)
    simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
    exact ⟨f.ij.pt ha hb,g.ij.pt hb hc,k.ij.pt ha hc⟩
  · have ha : X.Cl {sa,sb,sc} sa := Cl.mem (by simp)
    have hb : X.Cl {sa,sb,sc} sb := Cl.mem (by simp)
    have hc : X.Cl {sa,sb,sc} sc := Cl.mem (by simp)
    simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
    exact ⟨f.turn.third h ha hb,g.turn.third h hb hc,k.turn.third h ha hc⟩
  have ha : X.Cl ({U a,U b,U c} ∪ {sa,sb,sc}) (U a) := Cl.mem (by simp)
  have hs : X.Cl ({U a,U b,U c} ∪ {sa,sb,sc}) sa := Cl.mem (by simp)
  simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
  exact ⟨ha,Cl.mem (by simp),Cl.mem (by simp),f.ik.far h ha hs⟩

lemma unique (f : X.Face U i j k p q r) (g : X.Face U i j k p q r') : X.Same r r' := by
  have m := meet (X:=X) (A:={U i,U k}) (B:={p,q}) (T:={r,r'}) (U:={U i,U j,U k}) ?_ ?_ ?_
  · have r1 := three h (f.ij.ne h) (f.ik.ne h) (f.jk.ne h)
    have r2 := pair_two h i k
    have r3 := X.pair_le p q
    rw [f.ij.unit,f.jk.unit] at r3
    unfold Same
    linarith
  · have hi : X.Cl {U i,U k} (U i) := Cl.mem (by simp)
    have hk : X.Cl {U i,U k} (U k) := Cl.mem (by simp)
    simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
    exact ⟨f.ik.pt hi hk,g.ik.pt hi hk⟩
  · have hp : X.Cl {p,q} p := Cl.mem (by simp)
    have hq : X.Cl {p,q} q := Cl.mem (by simp)
    simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
    exact ⟨f.third h hp hq,g.third h hp hq⟩
  have hi : X.Cl ({U i,U k} ∪ {p,q}) (U i) := Cl.mem (by simp)
  have hp : X.Cl ({U i,U k} ∪ {p,q}) p := Cl.mem (by simp)
  simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
  exact ⟨hi,f.ij.far h hi hp,Cl.mem (by simp)⟩

/-- Two paths with the same ends and total rank three have a common edge between the ends. -/
lemma crossing {m d : Fin 4} {p₁ p₂ q₁ q₂ : ℕ} (e₁ : X.Edge U i m p₁) (e₂ : X.Edge U m k p₂)
    (f₁ : X.Edge U i d q₁) (f₂ : X.Edge U d k q₂) (hik : i ≠ k) (hmd : m ≠ d)
    (sq : X.F {p₁,p₂,q₁,q₂} ≤ 3) : ∃ w, X.Face U i m k p₁ p₂ w ∧ X.Face U i d k q₁ q₂ w := by
  have him := e₁.ne h
  have hmk := e₂.ne h
  have hid := f₁.ne h
  have hdk := f₂.ne h
  have rA : X.F {U i,U k} = 2 := two h hik
  have rB : X.F {p₁,p₂} = 2 := le_antisymm
    ((X.pair_le _ _).trans (by linarith [e₁.unit,e₂.unit])) (path_rank h e₁ e₂ hik)
  have rC : X.F {q₁,q₂} = 2 := le_antisymm
    ((X.pair_le _ _).trans (by linarith [f₁.unit,f₂.unit])) (path_rank h f₁ f₂ hik)
  have side {n : Fin 4} {a b : ℕ} (a₁ : X.Edge U i n a) (a₂ : X.Edge U n k b) :
      X.F ({U i,U k} ∪ {a,b}) = 3 := by
    rw [← three h (a₁.ne h) hik (a₂.ne h)]
    apply le_antisymm <;> apply rank_le
    · have hi : X.Cl {U i,U n,U k} (U i) := Cl.mem (by simp)
      have hn : X.Cl {U i,U n,U k} (U n) := Cl.mem (by simp)
      have hk : X.Cl {U i,U n,U k} (U k) := Cl.mem (by simp)
      simp only [mem_union,mem_insert,mem_singleton,or_imp,forall_and,forall_eq]
      exact ⟨⟨hi,hk⟩,a₁.pt hi hn,a₂.pt hn hk⟩
    have hi : X.Cl ({U i,U k} ∪ {a,b}) (U i) := Cl.mem (by simp)
    have ha : X.Cl ({U i,U k} ∪ {a,b}) a := Cl.mem (by simp)
    simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
    exact ⟨hi,a₁.far h hi ha,Cl.mem (by simp)⟩
  have rAB := side e₁ e₂
  have rAC := side f₁ f₂
  have rBC : X.F ({p₁,p₂} ∪ {q₁,q₂}) ≤ 3 := by
    refine le_trans (le_of_eq (congrArg X.F ?_)) sq
    ext x
    simp only [mem_union,mem_insert,mem_singleton]
    tauto
  have rABC : 4 ≤ X.F ({U i,U k} ∪ ({p₁,p₂} ∪ {q₁,q₂})) := by
    rw [← four h him hid hik hmd hmk hdk]
    apply rank_le
    have hi : X.Cl ({U i,U k} ∪ ({p₁,p₂} ∪ {q₁,q₂})) (U i) := Cl.mem (by simp)
    have hv : X.Cl ({U i,U k} ∪ ({p₁,p₂} ∪ {q₁,q₂})) p₁ := Cl.mem (by simp)
    have hv' : X.Cl ({U i,U k} ∪ ({p₁,p₂} ∪ {q₁,q₂})) q₁ := Cl.mem (by simp)
    simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
    exact ⟨hi,e₁.far h hi hv,f₁.far h hi hv',Cl.mem (by simp)⟩
  obtain ⟨w,wA,wB,wC,wr⟩ := X.common {U i,U k} {p₁,p₂} {q₁,q₂} (by linarith) (by linarith)
    (by linarith)
  have ew : X.F {w} = 1 := by linarith
  have w1 : 2 ≤ X.F {U i,w} := by
    have m := meet (X:=X) (A:={U i,w}) (B:={p₁,p₂}) (T:={w}) (U:={U i,U m,U k})
      (by simp [Cl.mem]) (by simp only [mem_singleton,forall_eq]; exact wB.le) (by
        have hi : X.Cl ({U i,w} ∪ {p₁,p₂}) (U i) := Cl.mem (by simp)
        have hm := e₁.far h hi (Cl.mem (A:={U i,w} ∪ {p₁,p₂}) (by simp))
        simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
        exact ⟨hi,hm,e₂.far h hm (Cl.mem (by simp))⟩)
    linarith [three h him hik hmk]
  have w2 : 2 ≤ X.F {U k,w} := by
    have m := meet (X:=X) (A:={U k,w}) (B:={p₁,p₂}) (T:={w}) (U:={U i,U m,U k})
      (by simp [Cl.mem]) (by simp only [mem_singleton,forall_eq]; exact wB.le) (by
        have hk : X.Cl ({U k,w} ∪ {p₁,p₂}) (U k) := Cl.mem (by simp)
        have hm := e₂.near h hk (Cl.mem (A:={U k,w} ∪ {p₁,p₂}) (by simp))
        simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
        exact ⟨e₁.near h hm (Cl.mem (by simp)),hm,hk⟩)
    linarith [three h him hik hmk]
  have e : X.Edge U i k w := ⟨ew,wA.le,w1,w2⟩
  have last (a b : ℕ) (hr : X.F (insert w {a,b}) = X.F {a,b}) (hab : X.F {a,b} = 2) :
      X.F {a,b,w} ≤ 2 := by
    rw [← hab,← hr]
    apply le_of_eq
    congr 1
    ext x
    simp only [mem_insert,mem_singleton]
    tauto
  exact ⟨w,⟨e₁,e₂,e,last _ _ wB rB⟩,⟨f₁,f₂,e,last _ _ wC rC⟩⟩

/-- The product of an edge and a column, through both possible intermediate joints. -/
lemma product {d : Fin 4} {vij vik ejk cj ck : ℕ} (f : X.Face U i j k vij ejk vik)
    (g : X.Face U j k d ejk ck cj) (hid : i ≠ d) :
    ∃ w, X.Face U i j d vij cj w ∧ X.Face U i k d vik ck w := by
  refine crossing h f.ij g.ik f.ik g.jk hid (f.jk.ne h) ?_
  have h1 : X.F {vij,cj,ck} ≤ 3 := by
    linarith [X.add_one vij {cj,ck},X.pair_le cj ck,f.ij.unit,g.ik.unit,g.jk.unit]
  refine le_trans (rank_le ?_) h1
  have hv : X.Cl {vij,cj,ck} vij := Cl.mem (by simp)
  have hj : X.Cl {vij,cj,ck} cj := Cl.mem (by simp)
  have hk : X.Cl {vij,cj,ck} ck := Cl.mem (by simp)
  simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
  exact ⟨hv,hj,f.third h hv (g.turn.third h hj hk),hk⟩

/-- A path that closes a square with a second path lies on the same edge. -/
lemma same_edge {m d : Fin 4} {p₁ p₂ q₁ q₂ w : ℕ} (e : X.Face U i m k p₁ p₂ w)
    (f₁ : X.Edge U i d q₁) (f₂ : X.Edge U d k q₂) (hmd : m ≠ d)
    (sq : X.F {q₁,q₂,p₁,p₂} ≤ 3) : X.Face U i d k q₁ q₂ w := by
  refine ⟨f₁,f₂,e.ik,?_⟩
  have m := meet (X:=X) (A:={U i,U d,U k}) (B:={q₁,q₂,p₁,p₂}) (T:={q₁,q₂,w})
    (U:={U i,U m,U k,U d}) ?_ ?_ ?_
  · have r1 := three h (f₁.ne h) (e.ik.ne h) (f₂.ne h)
    have r2 := four h (e.ij.ne h) (e.ik.ne h) (f₁.ne h) (e.jk.ne h) hmd (f₂.ne h).symm
    linarith
  · have hi : X.Cl {U i,U d,U k} (U i) := Cl.mem (by simp)
    have hd : X.Cl {U i,U d,U k} (U d) := Cl.mem (by simp)
    have hk : X.Cl {U i,U d,U k} (U k) := Cl.mem (by simp)
    simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
    exact ⟨f₁.pt hi hd,f₂.pt hd hk,e.ik.pt hi hk⟩
  · simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
    exact ⟨Cl.mem (by simp),Cl.mem (by simp),e.third h (Cl.mem (by simp)) (Cl.mem (by simp))⟩
  have hi : X.Cl ({U i,U d,U k} ∪ {q₁,q₂,p₁,p₂}) (U i) := Cl.mem (by simp)
  simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
  exact ⟨hi,e.ij.far h hi (Cl.mem (by simp)),Cl.mem (by simp),Cl.mem (by simp)⟩

end

lemma Same.symm (h : X.Same p q) : X.Same q p := by
  unfold Same at *
  rwa [pair_comm]

lemma Same.cl (h : X.Same p q) (hp : X.F {p} = 1) (hA : X.Cl A p) : X.Cl A q := by
  refine cut (B:={p}) (by simpa using hA) ?_
  unfold Cl
  rw [hp]
  exact h.symm

lemma Same.trans (h : X.Same p q) (h' : X.Same q r) (hq : X.F {q} = 1) : X.Same p r := by
  unfold Same
  rw [← hq]
  apply rank_le
  simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
  exact ⟨h.symm.cl hq (Cl.mem (by simp)),h'.cl hq (Cl.mem (by simp))⟩

/-- Replace the middle edge of a face. -/
lemma Face.replace (f : X.Face U i j k p q r) (e : X.Edge U j k q') (s : X.Same q q') :
    X.Face U i j k p q' r := by
  refine ⟨f.ij,e,f.ik,le_trans (rank_le ?_) f.plane⟩
  simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
  exact ⟨Cl.mem (by simp),s.cl f.jk.unit (Cl.mem (by simp)),Cl.mem (by simp)⟩

end Space
end
end RateCut.Force
