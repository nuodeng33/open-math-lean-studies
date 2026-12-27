import FirstPeakFiniteExits
import FirstPeakPoleTen
import FirstPeakPoleEleven
import FirstPeakDiscriminant
import FirstNinthFinal

/-! Odd first-place exclusions on the two axes for a bounded quartic. The constant is unrestricted. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
open Tail
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 33000

open IsLocalRing
namespace Passage
variable {K : Type} [Field K] [CharZero K] [Algebra PencilField K]
    {A : ValuationSubring K} {q : FirstPlaces} {σ : FirstEmb K} {ρ : K}
    (hc : CenteredAtZero A.valuation) (hs : supports A.valuation q σ)
    (hf : Odd (firstInertia q)) (h : Passage A.valuation (original K σ) ρ)
include hc hs hf h

theorem tenth (ha : ((highCoeffs (original K σ).val).atScale ρ).a=1)
    (hb : A.valuation ((highCoeffs (original K σ).val).atScale ρ).b<1)
    (hg : A.valuation (ρ^7*(originalRows (original K σ).val).G)=1) :
    1<A.valuation (ρ^8*(originalRows (original K σ).val).t) := by
  by_contra! ht
  let _ : CharZero (ResidueField A) := residual_charZero hc
  let w := inputAt (original K σ) ρ
  have m := h.model hc
  obtain ⟨s,r,x,u⟩ := m.tenth_quotient hc ha hb hg ht
  rcases le_or_gt (A.valuation w.c) 1 with c|c
  · exact h.tenth_finite hc hs hf ha hb hg
      ((compact_iff _ _).mpr ⟨m.a,m.b,m.d,m.f,m.g,x,ht,u,c,s,r⟩)
  let y := shadow A w w.t 0 w.s w.r
  have a : y.a=1 := by change red A w.a=1;rw [show w.a=1 from ha,red_one]
  have b : y.b=0 := (red_vanish m.b).mpr hb
  have g : y.g≠0 := fun e => ((red_vanish m.g).mp e).ne hg
  exact avoid_discriminant hs hf ha m.d (Head.tenth_discriminant y a b g (m.pole_rows hc ht s r c))

theorem ninth (ha : A.valuation ((highCoeffs (original K σ).val).atScale ρ).a<1)
    (hb : ((highCoeffs (original K σ).val).atScale ρ).b=1) :
    1<A.valuation (ρ^8*(originalRows (original K σ).val).t) := by
  by_contra! ht
  have m := h.model hc
  obtain ⟨s,r,x,u⟩ := m.ninth_quotient hc ha hb ht
  have c := m.ninth_constant hc ht ha hb
  exact h.ninth_finite Ninth.verified_six hc hs hf ha hb
    ((compact_iff _ _).mpr ⟨m.a,m.b,m.d,m.f,m.g,x,ht,u,c,s,r⟩)

#print axioms tenth
#print axioms ninth
end Passage
end
end MultiplicationBudget.BReflection.GeometricMass.Peak
