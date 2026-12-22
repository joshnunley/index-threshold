import Programs.Cells

namespace RateCut.Cert.CapCode
open Fraction Palette
open scoped Classical
noncomputable section

variable {I : Type} {n m : ℕ} {G : Graph}

def siteArc : Site Unit n → Site Unit n → Bool → Bool → Prop
  | .tip,.top j,_,_ => j = Fin.last 2
  | .row _ b i,.row _ d j,same,edge =>
      i = Fin.last n ∧ d = false ∧ j = 0 ∧ (if b then same else edge) = true
  | _,_,_,_ => False

lemma sites (e : G.D ≃ Fin m) (x y : Site G.D n) :
    siteArc (st x) (st y) (decide (coord e (si x) = coord e (si y)))
      (Padding.arc (matrix G e) (coord e (si x)) (coord e (si y))) ↔ y ∈ Site.miss G n x := by
  cases x with
  | top => cases y <;> simp [st,siteArc,Site.miss]
  | tip => cases y <;> simp [st,siteArc,Site.miss]
  | row i b j =>
    cases y <;> cases b <;> by_cases h : j = Fin.last n <;>
      simp [st,si,coord,siteArc,Site.miss,h,Site.src,Padding.read_arc,Fin.val_inj]
    all_goals grind

lemma groups (e : I ≃ Fin m) (k : Tag I n) (y : Site I n) :
    (st y ∈ Site.list (tg k) ∧ ((si (st y)).isSome = true →
      decide (coord e (ti k) = coord e (si y)) = true)) ↔ y ∈ Site.list k := by
  cases k <;> cases y <;> simp [st,tg,ti,si,coord,Site.list,Fin.val_inj]
  all_goals grind

lemma tags (e : I ≃ Fin m) (k l : Tag I n) :
    (tg l = tg k ∧ decide (coord e (ti k) = coord e (ti l)) = true) ↔ l = k := by
  cases k <;> cases l <;> simp [tg,ti,coord,Fin.val_inj]
  grind

def rule (P : Test) : Wire Unit n P → Wire Unit n P → Bool → Bool → Prop
  | .inl x,.inl y,s,b => siteArc x y s b
  | .inl _,.inr _,_,_ => False
  | .inr (k,i),.inl y,s,_ =>
      P.rule (y ∈ Site.list k ∧ ((si y).isSome = true → s = true)) (fun _ => False) i
  | .inr (k,i),.inr (l,j),s,_ =>
      P.rule False (fun z => (l = k ∧ s = true) ∧ j = z) i

end
end RateCut.Cert.CapCode
