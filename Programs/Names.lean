import Programs.Pack

namespace RateCut.Cert.DiagramCode
open Source Mark Primrec
open scoped Classical
noncomputable section

abbrev Tag := Fold.Tag
abbrev Four := ℕ × ℕ × ℕ × ℕ
/-- Sizes of label and port lists, three distinguished indices,
    port records (index, endpoints, label), and ordered square sides. -/
abbrev Data := (ℕ × ℕ) × (ℕ × ℕ × ℕ) × List Four × List Four

variable {L P Q : Type} {a b : ℕ}
  (D : Diagram L P Q) (e : L ≃ Fin a) (p : P ≃ Fin b)

def port (s : P) : Four :=
  ((p s).val,(D.a s).val,(D.b s).val,(e (D.lab s)).val)
def square (q : Q) : Four := ((p (D.x q)).val,(p (D.y q)).val,(p (D.u q)).val,(p (D.v q)).val)

structure Describes (c : Data) (D : Diagram L P Q) (e : L ≃ Fin c.1.1)
    (p : P ≃ Fin c.1.2) : Prop where
  unit : c.2.1.1 = (e D.e).val
  base : c.2.1.2.1 = (p D.unitPort).val
  mark : c.2.1.2.2 = (p D.marked).val
  ports : ∀ z, z ∈ c.2.2.1 ↔ ∃ s, port D e p s = z
  squares : ∀ z, z ∈ c.2.2.2 ↔ ∃ q, square D p q = z

def Presents (c : Data) (D : Diagram L P Q) := ∃ e p, Describes c D e p

def label : Mark L P → Tag
  | datum i h => (i.val+4,(e h).val)
  | mask s => (0,(p s).val)
  | out i => (1,i.val)
  | sum => (2,0)
  | weighted => (3,0)

theorem inj : Function.Injective (label e p) := by
  intro x y
  cases x <;> cases y <;> simp [label,Fin.val_inj]

def nodes := (Finset.univ : Finset Node).toList.map Fin.val

lemma node_mem (i : ℕ) : i ∈ nodes ↔ ∃ j : Node, j.val = i := by simp [nodes]

def labels (c : Data) : List Tag :=
  ([(2,0),(3,0)] ++ nodes.map (fun i => (1,i)) ++
    (List.range c.1.2).map (fun s => (0,s)) ++
    nodes.flatMap (fun i => (List.range c.1.1).map fun j => (i+4,j))).dedup

lemma cover {c : Data} (e : L ≃ Fin c.1.1) (p : P ≃ Fin c.1.2) (x : Tag) :
    x ∈ labels c ↔ ∃ y, label e p y = x := by
  simp only [labels,List.mem_dedup,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,
    List.mem_map,List.mem_range,List.mem_flatMap,node_mem]
  constructor
  · rintro ((((rfl|rfl)|⟨i,⟨j,rfl⟩,rfl⟩)|⟨s,hs,rfl⟩)|⟨i,⟨j,rfl⟩,y,hy,rfl⟩)
    · exact ⟨sum,rfl⟩
    · exact ⟨weighted,rfl⟩
    · exact ⟨out j,rfl⟩
    · obtain ⟨w,hw⟩ := p.surjective ⟨s,hs⟩
      exact ⟨mask w,by simp [label,hw]⟩
    obtain ⟨w,hw⟩ := e.surjective ⟨y,hy⟩
    exact ⟨datum j w,by simp [label,hw]⟩
  rintro ⟨(_|_|_|_|_),rfl⟩
  · rename_i i h
    exact .inr ⟨_,⟨i,rfl⟩,_,(e h).isLt,rfl⟩
  · rename_i s
    exact .inl (.inr ⟨_,(p s).isLt,rfl⟩)
  · rename_i i
    exact .inl (.inl (.inr ⟨_,⟨i,rfl⟩,rfl⟩))
  · exact .inl (.inl (.inl (.inl rfl)))
  exact .inl (.inl (.inl (.inr rfl)))

lemma plabels : Primrec labels := by
  have h : Primrec₂ (fun c : Data => fun i : ℕ =>
      (List.range c.1.1).map fun j => (i+4,j)) :=
    list_map (list_range.comp (fst.comp (fst.comp fst))) (show Primrec₂
      (fun t : Data × ℕ => fun j : ℕ => (t.2+4,j)) from
        (nat_add.comp (snd.comp fst) (const 4)).pair snd)
  exact Bundle.unique.comp (list_append.comp (list_append.comp (const _)
    (list_map (list_range.comp (snd.comp fst)) (show Primrec₂
      (fun _ : Data => fun s : ℕ => ((0:ℕ),s)) from (const 0).pair snd)))
      (list_flatMap (const nodes) h))
end
end RateCut.Cert.DiagramCode
