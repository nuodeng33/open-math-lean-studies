import FirstPoleTraceLemma
import FirstPoleOrdinaryBound
import FirstPoleActualTangent
import FirstPoleNullModes

/-! A pole on the integral representative cannot have an odd
scale above the parameter. This uses every possible common
divisor, including the coprime case. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000


variable {K : Type} [Field K] [CharZero K] [Algebra PencilField K]
    {A : ValuationSubring K}

theorem ordinary_hidden_impossible (hc : CenteredAtZero A.valuation)
    (x : AffineB.Fiber (target K dst₁)) (ht : Six.bounded A.valuation (highCoeffs x.val))
    (h4 : A.valuation ((AffineB.twelfth x.val).coeff 4)≤1)
    (hd : A.valuation (origInput x.val).c≤1) (ex : escapes A.valuation x)
    {ω : K} (hn : ω≠0) (he : A.valuation ω=freeScale A.valuation x)
    (hs : A.valuation ω<1) (large : A.valuation (parameter K)<A.valuation ω) : False := by
  let : CharZero (ResidueField A) := residual_charZero hc
  let T := AffineB.twelfth x.val
  let Y := AffineB.F x.val
  let V := vOf Y T
  let P := pOf Y T
  let R := Y%ₘT
  let f := shadow A ω
  have tr := Tangent.present hc x ht h4 hd hn he hs large
  dsimp only at tr
  rw [freeFactor_actual] at tr
  obtain ⟨z,t,h,v,w,l,d,k,g,j,np,_,_,eq,_⟩ := tr
  have r : z.Restricted := by
    unfold Tangent.Front.Restricted
    rw [l,g,j,d,v,k,w]
    simp only [shadow_coeff]
    exact ordinary_chart_rows hc x ht h4 hd ex hn he
  have nd : 0<z.H.natDegree := by
    rw [h]
    exact (odd_variation_degree hc x ht h4 hd hn he hs large).1
  have hr := visible_remainder hc x ht h4 hd hn he hs
  have top : (f R 0).coeff 4=view A ω R 8 := shadow_coeff _ _ _
  have pr (i : ℕ) (hi : 2 < i) : (f R 0).coeff i=(f R 0).coeff 4*z.V.coeff i := by
    rw [top,v]
    exact projected_even hr i hi
  obtain ⟨_,c,rel⟩ := target_hidden_division hc x ht h4 hd hn he hs large
  refine z.ordinary_exclusion (ρ:=c) r nd np pr ?_ eq (sixteen hc x ω)
  rw [t,h,d,top]
  exact rel

#print axioms ordinary_hidden_impossible
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
