import FirstPeakGrowth
import FirstPeakBoundedAxes
import FirstPeakFifth

/-! On the actual odd first place neither exclusive high axis can survive, with no size hypothesis on the low shifts. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
open Tail
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 33000

namespace Passage
variable {K : Type} [Field K] [CharZero K] [Algebra PencilField K]
    {A : ValuationSubring K} {q : FirstPlaces} {σ : FirstEmb K} {ρ : K}
    (hc : CenteredAtZero A.valuation) (hs : supports A.valuation q σ)
    (hf : Odd (firstInertia q)) (h : Passage A.valuation (original K σ) ρ)
include hc hs hf h

theorem no_tenthG (ha : ((highCoeffs (original K σ).val).atScale ρ).a=1)
    (hb : A.valuation ((highCoeffs (original K σ).val).atScale ρ).b<1)
    (hg : A.valuation (ρ^7*(originalRows (original K σ).val).G)=1) : False :=
  Wide.tenth (h.model hc) hc (h.tenth hc hs hf ha hb hg) ha hb hg

theorem no_ninth (ha : A.valuation ((highCoeffs (original K σ).val).atScale ρ).a<1)
    (hb : ((highCoeffs (original K σ).val).atScale ρ).b=1) : False :=
  Wide.ninth (h.model hc) hc (h.ninth hc hs hf ha hb) ha hb

omit hs hf in
theorem fifth_growth (ha : A.valuation ((highCoeffs (original K σ).val).atScale ρ).a<1)
    (hb : A.valuation ((highCoeffs (original K σ).val).atScale ρ).b<1)
    (hg : A.valuation (ρ^7*(originalRows (original K σ).val).G)=1) :
    let w := inputAt (original K σ) ρ
    1<A.valuation w.t ∧ A.valuation ((w.t⁻¹)^2*w.c)<1 ∧
    A.valuation (w.t⁻¹*w.s)<1 ∧ A.valuation (w.t⁻¹*w.r)<1 := by
  have t := h.fifth hc ha hb hg
  exact ⟨t,Wide.fifth (h.model hc) hc t ha hb hg⟩

#print axioms no_tenthG
#print axioms no_ninth
#print axioms fifth_growth
end Passage
end
end MultiplicationBudget.BReflection.GeometricMass.Peak
