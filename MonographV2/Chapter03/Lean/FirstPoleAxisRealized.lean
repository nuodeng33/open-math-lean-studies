import FirstPoleAxisNormalize
import FirstPoleAxisLength
import FirstPoleAxisRowMid

/-! Package the actual pole, its residue polynomials, and the
independent even labels in the same extension field. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000


variable {K : Type} [Field K] [CharZero K] [Algebra PencilField K]
    {A : ValuationSubring K}
namespace Tangent
structure Link (A : ValuationSubring K)
    (x : AffineB.Fiber (target K dst₁)) (c ω : K) (z : Axis (ResidueField A)) : Prop where
  hc : CenteredAtZero A.valuation
  ht : Six.bounded A.valuation (highCoeffs x.val)
  h4 : A.valuation ((AffineB.twelfth x.val).coeff 4)≤1
  hd : A.valuation c≤1
  hi : 1<A.valuation ((origInput x.val).c-c)
  hn : ω≠0
  he : A.valuation ω=freeScale A.valuation x
  hs : A.valuation ω<1
  v : z.V=shadow A ω (vOf (AffineB.F x.val) (freeFactor x.val c)) 0
  w : z.W=shadow A ω (wOf (AffineB.F x.val) (freeFactor x.val c)) 0
  l : z.L=shadow A ω (lOf (AffineB.F x.val) (freeFactor x.val c)) 0
  d : z.d=shadow A ω (vOf (AffineB.F x.val) (freeFactor x.val c)) 1
  k : z.k=shadow A ω (wOf (AffineB.F x.val) (freeFactor x.val c)) 1
  h : z.h=shadow A ω (lOf (AffineB.F x.val) (freeFactor x.val c)) 1
  r : z.R=shadow A ω (AffineB.F x.val%ₘfreeFactor x.val c) 0
  q : z.B=shadow A ω (AffineB.F x.val%ₘfreeFactor x.val c) 1

theorem acquire [CharZero (ResidueField A)] (hc : CenteredAtZero A.valuation)
    (x : AffineB.Fiber (target K dst₁)) (ht : Six.bounded A.valuation (highCoeffs x.val))
    (h4 : A.valuation ((AffineB.twelfth x.val).coeff 4)≤1)
    {c : K} (hd : A.valuation c≤1) (hz : (freeFactor x.val c).coeff 0=0)
    (hi : 1<A.valuation ((origInput x.val).c-c))
    (hs : freeScale A.valuation x<1) (large : A.valuation (parameter K)<freeScale A.valuation x) :
    ∃ (ω : K) (z : Axis (ResidueField A)), Link A x c ω z ∧ z.independent ∧
      (z.d.coeff 2= -2 ∨ z.d.coeff 2=0 ∧ z.h.coeff 2=1) := by
  obtain ⟨ω,hn,e,s⟩ := normalized_axis hc x ht h4 hd hz hi hs large
  have m := e.trans_lt hs
  obtain ⟨z,_,_,v,w,l,d,k,h,_,_,r,q,eq⟩ :=
    axis_input hc x ht h4 hd hz hi hn e m (large.trans_eq e.symm)
  refine ⟨ω,z,⟨hc,ht,h4,hd,hi,hn,e,m,v,w,l,d,k,h,r,q⟩,?_,?_⟩
  · have ind := sixteen hc x ω
    rw [eq] at ind
    exact ind
  rw [d,h,shadow_coeff,shadow_coeff]
  exact s

#print axioms acquire
end Tangent
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
