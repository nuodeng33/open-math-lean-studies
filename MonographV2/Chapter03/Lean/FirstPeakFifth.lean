import FirstPeakFifthConstant
import FirstPeakFifthFinite

/-! The full finite-quartic fifth chart is empty. This conclusion
is geometric and requires no parity assumptions. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
open IsLocalRing Tail
noncomputable section
set_option maxHeartbeats 1650000
set_option maxRecDepth 26000

variable {K : Type} [Field K] [CharZero K] [Algebra PencilField K]
    {A : ValuationSubring K}

theorem Model.fifth (hc : CenteredAtZero A.valuation)
    {Y : K[X]} {w : RowInput K} (h : Model A.valuation Y w)
    (ha : A.valuation w.a<1) (hb : A.valuation w.b<1) (hg : A.valuation w.g=1) :
    1<A.valuation w.t := by
  by_contra! ht
  exact (not_lt_of_ge (h.fifth_no_constant hc ha hb hg ht))
    (h.fifth_constant_pole hc ha hb hg ht)

theorem Passage.fifth (hc : CenteredAtZero A.valuation)
    {x : AffineB.Fiber (target K dst₁)} {ρ : K} (h : Passage A.valuation x ρ)
    (ha : A.valuation ((highCoeffs x.val).atScale ρ).a<1)
    (hb : A.valuation ((highCoeffs x.val).atScale ρ).b<1)
    (hg : A.valuation (ρ^7*(originalRows x.val).G)=1) :
    1<A.valuation (ρ^8*(originalRows x.val).t) :=
  Model.fifth hc (h.model hc) ha hb hg

#print axioms Model.fifth
#print axioms Passage.fifth
end
end MultiplicationBudget.BReflection.GeometricMass.Peak
