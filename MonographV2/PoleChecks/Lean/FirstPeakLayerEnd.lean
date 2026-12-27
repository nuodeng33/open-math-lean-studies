import FirstPeakLayerPacket
import FirstPeakPoleLayerApply

/-! On an actual odd-inertia place with integral quartic and arbitrary constant, the sixth chart belongs to the packet. The eighth coefficient may tie. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
open Tail FiniteLayer
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 33000
variable {K : Type} [Field K] [CharZero K] [Algebra PencilField K] [IsAlgClosed K]
    {A : ValuationSubring K} {q : FirstPlaces} {σ : FirstEmb K} {ρ : K}

theorem Passage.sixth_bounded_quartic (hc : CenteredAtZero A.valuation)
    (hs : supports A.valuation q σ) (ho : Odd (firstInertia q))
    (h : Passage A.valuation (original K σ) ρ)
    (ha : A.valuation ((highCoeffs (original K σ).val).atScale ρ).a<1)
    (hb : A.valuation ((highCoeffs (original K σ).val).atScale ρ).b<1)
    (hg : A.valuation (ρ^7*(originalRows (original K σ).val).G)<1)
    (hf : A.valuation (ρ^6*(originalRows (original K σ).val).F)=1)
    (ht : A.valuation (ρ^8*(originalRows (original K σ).val).t)≤1) :
    packet A.valuation (original K σ) := by
  rcases le_or_gt (A.valuation (inputAt (original K σ) ρ).c) 1 with hj|hj
  · exact h.sixth_packet hc hs ho ha hb hg hf ht hj
  rcases h.sixth_origin hc ha hb hg hf ht with p|⟨x,u,d,s,t,g,_,r,b⟩
  · exact p
  exfalso
  let y := ρ^3*target K dst₁ 29
  let w := inputAt (original K σ) ρ
  have pos : 0<A.valuation y := zero_le.trans_lt g
  have sizes : ∀ i, A.valuation (entries w y i)<1 := by
    intro i
    fin_cases i
    · exact ha
    · exact b
    · exact d
    · exact s
    · change A.valuation (w.g/y)<1
      rw [map_div₀,div_lt_one₀ pos]
      exact g
    · exact x
    · exact t
    · exact u
    change A.valuation (w.r/y)<1
    rw [map_div₀,div_lt_one₀ pos]
    exact r
  obtain ⟨δ,m,eq⟩ := FiniteLayer.prepare h hc hf sizes
  let _ : CharZero (IsLocalRing.ResidueField A) := residual_charZero hc
  exact PolarLayer.forbidden m hc (hj.trans_eq eq.symm) (PolarLayer.generic_at hc)

#print axioms Passage.sixth_bounded_quartic
end
end MultiplicationBudget.BReflection.GeometricMass.Peak

