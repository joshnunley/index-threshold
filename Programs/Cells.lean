import Programs.Record

namespace RateCut.Cert.CapCode
open Fraction Palette
open scoped Classical
noncomputable section

abbrev Wire (I : Type) (n : ℕ) (P : Test) := Site I n ⊕ Tag I n × P.D
variable {I : Type} {n : ℕ} (P : Test)

def st : Site I n → Site Unit n
  | .top j => .top j
  | .tip => .tip
  | .row _ t j => .row () t j

def tg : Tag I n → Tag Unit n
  | .roof j => .roof j
  | .link _ t j => .link () t j

def si : Site I n → Option I
  | .row i _ _ => some i
  | _ => none

def ti : Tag I n → Option I
  | .link i _ _ => some i
  | _ => none

def shade : Wire I n P → Wire Unit n P
  | .inl x => .inl (st x)
  | .inr (k,j) => .inr (tg k,j)

def pos : Wire I n P → Option I
  | .inl x => si x
  | .inr (k,_) => ti k

def live (z : Wire Unit n P) : Prop := (pos P z).isSome = true

lemma inj (x y : Wire I n P) :
    shade P x = shade P y → pos P x = pos P y → x = y := by
  rcases x with (x|⟨k,j⟩) <;> rcases y with (y|⟨l,h⟩)
  · cases x <;> cases y <;> simp [shade,pos,si,st]
    grind
  · simp [shade]
  · simp [shade]
  cases k <;> cases l <;> simp [shade,pos,tg,ti]
  grind

lemma loc (x : Wire I n P) : live P (shade P x) ↔ (pos P x).isSome = true := by
  rcases x with (x|⟨k,j⟩)
  · cases x <;> exact Iff.rfl
  cases k <;> exact Iff.rfl

lemma fixed (z : Wire Unit n P) (h : ¬ live P z) :
    ∃ x : Wire I n P, shade P x = z ∧ pos P x = none := by
  rcases z with (j|⟨k,r⟩)
  · cases j with
    | top a => exact ⟨.inl (.top a),rfl,rfl⟩
    | tip => exact ⟨.inl .tip,rfl,rfl⟩
    | row => exact False.elim (h rfl)
  cases k with
  | roof a => exact ⟨.inr (.roof a,r),rfl,rfl⟩
  | link => exact False.elim (h rfl)

lemma per_vertex (z : Wire Unit n P) (h : live P z) (i : I) :
    ∃ x, shade P x = z ∧ pos P x = some i := by
  rcases z with (j|⟨k,r⟩)
  · cases j with
    | top | tip => simp [live,pos,si] at h
    | row _ t a => exact ⟨.inl (.row i t a),rfl,rfl⟩
  cases k with
  | roof => simp [live,pos,ti] at h
  | link _ t a => exact ⟨.inr (.link i t a,r),rfl,rfl⟩

end
end RateCut.Cert.CapCode
