import FirstPoleTangentFront
import FirstPoleNonzero
import FirstPoleTheta

/-! Presentation over the actual residue field for either choice
of integral representative. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 2900000
set_option maxRecDepth 20000


variable {K : Type} [Field K] [CharZero K] [Algebra PencilField K]
    {A : ValuationSubring K} {ω : K}

namespace Tangent
theorem present (hc : CenteredAtZero A.valuation)
    (x : AffineB.Fiber (target K dst₁)) (ht : Six.bounded A.valuation (highCoeffs x.val))
    (h4 : A.valuation ((AffineB.twelfth x.val).coeff 4)≤1)
    {c : K} (hd : A.valuation c≤1) (hn : ω≠0) (he : A.valuation ω=freeScale A.valuation x)
    (hs : A.valuation ω<1) (large : A.valuation (parameter K)<A.valuation ω) :
    let T := freeFactor x.val c
    let Y := AffineB.F x.val
    let f := shadow A ω
    let V := vOf Y T
    let L := lOf Y T
    let W := wOf Y T
    let P := pOf Y T
    let R := Y%ₘT
    ∃ z : Front (ResidueField A),
      z.T=f T 0 ∧ z.H=f T 1 ∧ z.V=f V 0 ∧ z.W=f W 0 ∧ z.L=f L 0 ∧
      z.d=f V 1 ∧ z.k=f W 1 ∧ z.h=f L 1 ∧ z.J=f P 1 ∧
      (f P 0).natDegree≤5 ∧ (f R 0).natDegree≤5 ∧ (f R 1).natDegree≤5 ∧
      f Y 0=f R 0+z.T*f P 0+z.T*z.T*z.V ∧
      0=f R 1+z.H*f P 0+z.T*z.J+2*z.T*z.H*z.V+z.T*z.T*z.d := by
  intro T Y f V L W P R
  have ht' : Centered T 12 := freeFactor_center _ _
  have hy : Centered Y 32 := AffineB.F_top _
  have hl : L.natDegree≤6 := (free_upper_entries x.val c).2.2
  have hp : P.natDegree<12 := p_bound ht'
  have hr : R.natDegree<12 := rem_bound ht'.monic ht'.degree (by decide)
  obtain ⟨mt,nt,dt⟩ := shadow_center (A:=A) (ω:=ω) (n:=6) ht' (by decide)
  obtain ⟨mv,nv,dv⟩ := shadow_center (A:=A) (ω:=ω) (n:=4) (v_top hy ht') (by decide)
  obtain ⟨mw,nw,dw⟩ := shadow_center (A:=A) (ω:=ω) (n:=2) (w_top hy ht') (by decide)
  obtain ⟨t,k,even,odd⟩ := freeFactor_equations hc x ht h4 hd hn he hs
  change f Y 1=f R 1+f T 1*f P 0+f T 0*f P 1+2*f T 0*f T 1*f V 0+f T 0*f T 0*f V 1 at odd
  have zero : f Y 1=0 := shadow_zero_of_small hn
    (target_grade A.valuation (A.valuation (parameter K)) hc x le_rfl) large
  rw [zero] at odd
  have p0 : (f P 0).natDegree≤5 := shadow_degree hp
  have r1 : (f R 1).natDegree≤5 := shadow_degree (by omega)
  have high := front_cut mt nt dt p0 r1 odd
  let z : Front (ResidueField A) :=
    ⟨f T 0,f T 1,f V 0,f W 0,f L 0,f V 1,f W 1,f L 1,f P 1,mt,nt,mv,nv,mw,nw,
      shadow_degree (by omega),dt,dv,dw,shadow_degree (by omega),shadow_degree (by omega),t,k,high⟩
  exact ⟨z,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,p0,shadow_degree hr,r1,even,odd⟩

#print axioms present
end Tangent
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
