import Edge.Diagram

/-! The six main broadcast checks and oriented port contributions. -/
namespace RateCut.Source.Diagram
open Mark Equiv
open scoped Classical
noncomputable section

variable {L P Q I K : Type} [Field K] {D : Diagram L P Q} {σ : L → Perm I}

abbrev Data (L P I K : Type) := Mark L P → I → K
abbrev Form (L P I K : Type) [Field K] := Data L P I K →ₗ[K] (I → K)

def coeff (D : Diagram L P Q) (σ : L → Perm I) (K : Type) [Field K]
    (i : Node) (s : P) : (I → K) →ₗ[K] (I → K) :=
  if D.a s = i then LinearMap.id
  else if D.b s = i then -act K ((σ (D.lab s))⁻¹) else 0

def gain (D : Diagram L P Q) (σ : L → Perm I) (i : Node) (s : P) :=
  if D.a s = i then σ (D.lab s) else (σ (D.lab s))⁻¹

lemma act_inj (τ : Perm I) (x : I → K) (h : act K τ x = 0) : x = 0 := by
  funext i
  have hy : x (τ.symm (τ i)) = 0 := congrFun h (τ i)
  simpa using hy

lemma coeff_inj {i : Node} {s : P} (h : D.touches i s) {x : I → K}
    (he : D.coeff σ K i s x = 0) : x = 0 := by
  rcases h with ha|hb
  · simpa [coeff,ha] using he
  apply act_inj ((σ (D.lab s))⁻¹)
  simpa [coeff,hb,show D.a s ≠ i from hb ▸ D.sides s] using he

lemma coeff_off {i : Node} {s : P} (h : ¬ D.touches i s) :
    D.coeff σ K i s = 0 := by
  rw [coeff,ite_eq_right (show D.a s ≠ i from fun he => h (Or.inl he)),
    ite_eq_right (show D.b s ≠ i from fun he => h (Or.inr he))]

lemma cancel {i j : Node} {s : P} (h : Joins (D.a s) (D.b s) i j) (x : I → K) :
    D.coeff σ K i s x + act K (D.gain σ i s) (D.coeff σ K j s x) = 0 := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · simp only [coeff,gain,↓reduceIte,D.sides s,LinearMap.id_apply,LinearMap.neg_apply,map_neg]
    funext t
    change x t + -x ((σ (D.lab s)) ((σ (D.lab s)).symm t)) = 0
    simp
  simp [coeff,gain,D.sides s]

variable [Fintype L] [Fintype P]

def subtotal (i : Node) : Form L P I K := ∑ h : L, LinearMap.proj (datum i h)

def masks (D : Diagram L P Q) (σ : L → Perm I) (K : Type) [Field K]
    (i : Node) : Form L P I K :=
  ∑ s : P, (D.coeff σ K i s).comp (LinearMap.proj (mask s))

def weightedRow (σ : L → Perm I) : Form L P I K :=
  ∑ i : Node, ∑ h : L, (act K (σ h)).comp (LinearMap.proj (datum i h))

def base (D : Diagram L P Q) (σ : L → Perm I) (K : Type) [Field K] :
    Data L P I K →ₗ[K] (Checks → I → K) := LinearMap.pi fun
  | .inl i => LinearMap.proj (out i) - (subtotal i + D.masks σ K i)
  | .inr false => LinearMap.proj sum - ∑ i : Node, subtotal i
  | .inr true => LinearMap.proj weighted - weightedRow σ

structure Good (z : Data L P I K) (D : Diagram L P Q) (σ : L → Perm I) : Prop where
  output (i : Node) : z (out i) = (∑ h, z (datum i h)) +
    ∑ s, D.coeff σ K i s (z (mask s))
  total : z sum = ∑ i, ∑ h, z (datum i h)
  weight : z weighted = ∑ i, ∑ h, act K (σ h) (z (datum i h))

theorem good {z : Data L P I K} (h : D.base σ K z = 0) : Good z D σ := by
  constructor
  · intro i
    simpa [base,subtotal,masks,LinearMap.sum_apply,sub_eq_zero] using congrFun h (.inl i)
  · simpa [base,subtotal,LinearMap.sum_apply,sub_eq_zero] using congrFun h (.inr false)
  simpa [base,weightedRow,LinearMap.sum_apply,sub_eq_zero] using congrFun h (.inr true)

end
end RateCut.Source.Diagram
