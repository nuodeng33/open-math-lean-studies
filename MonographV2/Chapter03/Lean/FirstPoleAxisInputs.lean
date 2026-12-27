import FirstPoleAxisChart
import FirstPoleActualTangent
import FirstPolePrimal

/-! The pole in the constant forces the projected quotient to vanish
in both layers, even when the two shifts in the octic are unbounded. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 2900000
set_option maxRecDepth 20000


variable {K : Type} [Field K] [CharZero K] [Algebra PencilField K]
    {A : ValuationSubring K} {ω : K}

namespace Tangent
theorem axis_input (hc : CenteredAtZero A.valuation)
    (x : AffineB.Fiber (target K dst₁)) (ht : Six.bounded A.valuation (highCoeffs x.val))
    (h4 : A.valuation ((AffineB.twelfth x.val).coeff 4)≤1)
    {c : K} (hd : A.valuation c≤1) (hz : (freeFactor x.val c).coeff 0=0)
    (hi : 1<A.valuation ((origInput x.val).c-c)) (hn : ω≠0) (he : A.valuation ω=freeScale A.valuation x)
    (hs : A.valuation ω<1) (large : A.valuation (parameter K)<A.valuation ω) :
    let T := freeFactor x.val c
    let Y := AffineB.F x.val
    let f := shadow A ω
    let V := vOf Y T
    let L := lOf Y T
    let W := wOf Y T
    let P := pOf Y T
    let R := Y%ₘT
    ∃ z : Axis (ResidueField A),
      z.T=f T 0 ∧ z.H=f T 1 ∧ z.V=f V 0 ∧ z.W=f W 0 ∧ z.L=f L 0 ∧
      z.d=f V 1 ∧ z.k=f W 1 ∧ z.h=f L 1 ∧ z.J=f P 1 ∧
      z.P=f P 0 ∧ z.R=f R 0 ∧ z.B=f R 1 ∧
      f Y 0=z.R+z.T*z.P+z.T*z.T*z.V := by
  intro T Y f V L W P R
  obtain ⟨w,t,h,v,k,l,d,b,m,j,_,r0,r1,e,y⟩ := present hc x ht h4 hd hn he hs large
  have p : projectedAt A ω V P := pole_quotient hc x ht h4 hd hn he hs hi
  obtain ⟨u,odd⟩ := projected_odd p
  have c0 : w.T.coeff 0=0 := by
    rw [t,shadow_coeff]
    change layer A ω 0 ((freeFactor x.val c).coeff 0)=0
    rw [hz,layer_zero]
  have nh : w.H≠0 := by
    rw [h]
    exact freeFactor_nonzero hc x ht h4 hd hn he large
  have p4 : (f P 0).coeff 4=view A ω P 8 := shadow_coeff _ _ _
  have p0 (i : ℕ) (i2 : 2 < i) : (f P 0).coeff i=(f P 0).coeff 4*w.V.coeff i := by
    rw [p4,v]
    exact projected_even p i i2
  have p1 : w.J=C ((f P 0).coeff 4)*w.d+C u := by
    rw [j,p4,d]
    exact odd
  let z : Axis (ResidueField A) :=
    ⟨w,f P 0,f R 0,f R 1,u,c0,nh,r0,r1,p0,p1,y⟩
  exact ⟨z,t,h,v,k,l,d,b,m,j,rfl,rfl,rfl,e⟩

#print axioms axis_input
end Tangent
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
