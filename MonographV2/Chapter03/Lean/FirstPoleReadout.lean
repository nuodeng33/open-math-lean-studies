import FirstPolePivotHigh
import FirstPoleRowRecur

/-! Each projected row retrieves exactly one coefficient two places
below it. This also works when the free P₁₁ is nonzero. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 1550000
set_option maxRecDepth 18000
variable {K : Type} [Field K] {A : ValuationSubring K}
  [CharZero (ResidueField A)] {τ : K} {D : IntermediateField ℚ (ResidueField A)}

theorem known_iff {i : ℕ} {x y : K} (hτ : τ ≠ 0)
    (hx : known A τ D i x)
    (hy : (parityGrade A.valuation (A.valuation τ)).pure i y) :
    layer A τ i (x-y)∈D ↔ layer A τ i y∈D := by
  rw [layer_sub hτ hx.1 hy]
  constructor
  · intro h
    have z := D.sub_mem hx.2 h
    rwa [sub_sub_cancel] at z
  exact D.sub_mem hx.2

theorem linear_pivot (hτ : τ≠0) (hs : A.valuation τ<1)
    {T V W L P : K[X]} {t d r h : K}
    (v0 : tracked A τ D V)
    (base : tracked A τ D (basePart T V W L P t d r h))
    (hh : known A τ D 0 h)
    (pg : (parityGrade A.valuation (A.valuation τ)).Good P)
    (hp6 : view A τ P 6 ∈ D) (hp8 : view A τ P 8 ∈ D)
    (i : ℕ) (hi : 2 ≤ i) (hpi : view A τ P i ∈ D) :
    layer A τ i (cut V i (linearPart T V W L P t d r h))∈D ↔
      view A τ P (i-2)∈D := by
  let B := basePart T V W L P t d r h
  have six : known A τ D 8 (P.coeff 6) :=
    known.cast (i:=6) (by decide) ⟨pg 6,hp6⟩
  have eight : known A τ D 8 (P.coeff 8) := ⟨pg 8,hp8⟩
  have idx : known A τ D i (P.coeff i) := ⟨pg i,hpi⟩
  have l8 : known A τ D 8 (B.coeff 8-(P.coeff 6+h*P.coeff 8)) :=
    known.sub hτ (base.known_at 8) (six.add hτ (hh.mul hτ hs eight))
  have mi : known A τ D i (h*P.coeff i) :=
    known.cast (by omega) (hh.mul hτ hs idx)
  have pv : known A τ D i ((B.coeff 8-(P.coeff 6+h*P.coeff 8))*V.coeff i) :=
    known.cast (by omega) (l8.mul hτ hs (v0.known_at i))
  have q := known.sub hτ (known.sub hτ (base.known_at i) mi) pv
  have j : (i-2)%2=i%2 := by omega
  have hy : (parityGrade A.valuation (A.valuation τ)).pure i (P.coeff (i-2)) :=
    ⟨(pg _).1,fun h => (pg _).2 (j.trans h)⟩
  have eq : cut V i (linearPart T V W L P t d r h)=
      B.coeff i-h*P.coeff i-(B.coeff 8-(P.coeff 6+h*P.coeff 8))*V.coeff i-P.coeff (i-2) := by
    rw [linear_split,cut,coeff_sub,coeff_sub,axis_coeff _ _ _ hi,
      axis_coeff _ _ 8 (by decide)]
    change B.coeff i-(P.coeff (i-2)+h*P.coeff i)-
      (B.coeff 8-(P.coeff 6+h*P.coeff 8))*V.coeff i=_
    ring
  rw [eq,known_iff hτ q hy,view,layer,layer,j]

#print axioms known_iff
#print axioms linear_pivot
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
