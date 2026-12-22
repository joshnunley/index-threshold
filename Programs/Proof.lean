import Programs.Ports

namespace RateCut.Cert.DiagramCode
open Source Mark
open scoped Classical
noncomputable section

variable {L P Q : Type} {c : Data} {D : Diagram L P Q}

lemma admissible {x : Mark L P} {S : Set (Mark L P)} (h : D.Want x S) : x ∉ S := by
  cases h with
  | row => simp
  | check => simp
  | spread => exact fun h => h
  | port s => exact fun h => D.sides s h
  | square => exact fun h => h rfl
  | pair => exact fun h => h.2 rfl

theorem table_ok [Fintype L] [Fintype P] (hc : Presents c D) :
    Bundle.represents D.board (table c) := by
  obtain ⟨e,p,h⟩ := hc
  obtain ⟨f,hf⟩ := Bundle.order_of (labels c) (label e p) (inj e p)
    (by unfold labels; exact List.nodup_dedup _) (cover e p)
  refine ⟨f,?_⟩
  change ∀ (x : Mark L P) (J : Set (Mark L P)), _
  intro x J
  change ((f x).val,Bundle.mask f J) ∈ (Fold.pack (labels c) (assemble c)).2 ↔
    x ∉ J ∧ D.game x J
  rw [Fold.mem_pack,Fold.readout hf,assemble_ok h hf]
  constructor
  · rintro ⟨t,S,hw,ht⟩
    obtain rfl := inj e p (Prod.mk.inj ht).1
    obtain rfl := Bundle.inj_mask f (Prod.mk.inj ht).2
    exact ⟨by simp,_,hw,admissible hw,rfl⟩
  rintro ⟨_,S,hw,_,rfl⟩
  exact ⟨_,_,hw,rfl⟩

def original (c : Data) := Bundle.output 5 (table c)
theorem original_primitive : Primrec original :=
  Bundle.primitive.comp (Primrec.const 5) table_primitive

theorem original_ok [Fintype L] [Fintype P] (hc : Presents c D) :
    Padding.numbered (D.board.unicast 5) (original c) :=
  Bundle.correct (table_ok hc) 5
end
end RateCut.Cert.DiagramCode
