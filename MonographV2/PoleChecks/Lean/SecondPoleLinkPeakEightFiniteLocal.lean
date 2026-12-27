import SecondPoleLinkPeakEightSystem
import SecondPoleLinkPeakEightMotion
import SecondPoleLinkPeakEightTestEnd
import SecondPoleLinkPeakEightAffine

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000
variable {K : Type} [Field K] {Y T V W P L O : ℕ→K}

structure Derivatives (z : Upper.Raw K) (Y T V W P L O : ℕ→K)
    (x u t c s r H J : K) : Prop where
  r4 : raw4 V W P O t 0 s r+c*(-x*H/3)=0
  r5 : raw5 V W P L O t 0 s+c*(2*s)=0
  r6 : raw6 T V W P L O t 0 s r+c*(2*r-V 6*(x*H/3))=0
  r7 : raw7 Y T V W P L O t 0 s r+c*(-4*(z.a*r+z.b*s)+
    (Y 30*V 6/4-V 4)*(x*H/3)+x*J-H*x^2/6)=0
  r8 : Final.row6 T V W P L O t 0 s+c*(x*(Upper.c1 V W L+x*Upper.c2 V W L-8*z.a*x^2-s)+
    z.f*(u-2*t)+2*s*Final.termM6 V)=0
  r9 : Final.row5 T V W P L O t 0 s r+c*(x*(Upper.d1 V W P L+x*Upper.d2 V W L-8*z.b*x^2-r)+
    z.g*(u-2*t)+2*r*V 4+2*s*Final.termM5 V-x*H/3*V 2)=0

theorem derivatives [CharZero K] {z : Upper.Raw K} {x u t c s r H J h₀ : K}
    (src : Upper.Source z Y T V W P L) (top : Upper.Equations z V W P L x u s r)
    (lo : Lower Y T V W P L O t c s r)
    (η : x*H=3*z.e) (k : P 7-P 11*V 4=h₀) (j : H*x^2=6*h₀+6*x*J) :
    Derivatives z Y T V W P L O x u t c s r H J := by
  have h : x*H=3*P 11 := by rw [src.p9,η]
  constructor
  · have q := lo.fourth
    unfold raw4 at q ⊢
    linear_combination q-c*h/3
  · have q := lo.fifth
    unfold raw5 at q ⊢
    linear_combination q
  · have q := lo.sixth
    unfold raw6 at q ⊢
    linear_combination q-c*V 6*h/3
  · have q := lo.seventh
    unfold raw7 base7 raw5 raw6 at q ⊢
    rw [src.solveV2,src.solveV3,src.tag2,src.tag3] at q ⊢
    linear_combination q+c*(k-j/6+(z.y 30*z.z*(1/4*z.y 30*z.z-2*z.a)/4-V 4)*h/3)
  · have q := lo.eighth
    have e := top.1
    unfold Final.row6 Final.termC6 Final.termL6 at q ⊢
    unfold Upper.c0 at e
    rw [src.l6] at q ⊢
    linear_combination q+c*e
  have q := lo.ninth
  have e := top.2
  unfold Final.row5 Final.termC5 Final.termL5 Final.termN5 at q ⊢
  unfold Upper.d0 at e
  rw [src.l7] at q ⊢
  linear_combination q+c*(e-V 2*h/3)

#print axioms Derivatives
#print axioms derivatives
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector

namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare IsDedekindDomain
open MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 22000
set_option synthInstance.maxHeartbeats 180000

local instance insidePeakEightDerivative1 : Algebra PencilField PencilSource := pencilAlgebra familyTwo familyTwo_injective
local instance insidePeakEightDerivative2 : Algebra PencilBase PencilSource := pencilBaseAlgebra familyTwo familyTwo_injective
local instance insidePeakEightDerivative3 : IsScalarTower PencilBase PencilField PencilSource := pencilTower familyTwo familyTwo_injective
local instance insidePeakEightDerivative4 : Module.Finite PencilField PencilSource := actualPencilFinite familyTwo familyTwo_injective
local instance insidePeakEightDerivative5 : Algebra.IsSeparable PencilField PencilSource := inferInstance
local instance insidePeakEightDerivative6 : Module.IsTorsionFree PencilBase PencilSource :=
  .trans_faithfulSMul PencilBase PencilField PencilSource
local notation "C₂" => SecondOriginalIntegral
local instance insidePeakEightDerivative7 : IsDedekindDomain C₂ :=
  IsIntegralClosure.isDedekindDomain PencilBase PencilField PencilSource C₂
local instance insidePeakEightDerivative8 : IsFractionRing C₂ PencilSource :=
  integralClosure.isFractionRing_of_finite_extension PencilField PencilSource


open MultiplicationBudget.PencilTwist
open MultiplicationBudget.PencilTwist.Terminal SecondPole
local instance insidePeakEightDerivative9 (R : Type) [CommRing R] [Algebra ℚ R] : Algebra ℚ (DualNumber R) := secondDualRatAlgebra R

open SecondWide

theorem second_octic_derivatives :
    let z := secondOriginalEvenRow
    Sector.Derivatives secondUpperRaw preY preT preV preW preP preL preO
      z.x z.u z.t z.c z.s secondOriginalOddRow.r secondFiniteActualH.snd secondFiniteActualH1.snd := by
  have ce : preP 7-preP 11*preV 4=secondFiniteActualH0.snd := by
    let Y := secondOriginalDualTarget
    let w := secondOriginalDualRow
    let T := sectionT Y w
    obtain ⟨hy,hY,hT⟩ := second_upper_grade
    have ht : SectionOK Y w T := sectionT_ok hy _
    obtain ⟨hV,hP,hW,_⟩ := finite_high_graded_div (secondDualGrade (fractionSign P31)) hy ht.cent hY hT
    have h' := (second_dual_heads (hW 2).1 (hW 1).1 (hV 6).1 (hV 5).1).2.2.2.2.2.2.1
    have e0 : ((pOf Y T).coeff 11).fst=0 := (hP 11).1
    rw [←h']
    change preP 7-preP 11*preV 4=preP 7-(((pOf Y T).coeff 11).fst*((vOf Y T).coeff 4).snd+preP 11*preV 4)
    rw [e0,zero_mul,zero_add]
  exact Sector.derivatives second_upper_source second_upper_original second_octic_lower
    second_upper_eta ce secondFiniteActual_high_zero

#print axioms second_octic_derivatives

end
end MultiplicationBudget.BReflection.Semilinear


namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector.Derivatives
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
variable {K : Type} [Field K] [CharZero K] {Y T V W P L O : ℕ→K}
    {z : Upper.Raw K} {x u t c s r H J : K}
    (lo : Derivatives z Y T V W P L O x u t c s r H J)
    {μ A B τ : K} (a : A≠0) (b : B≠0) (k : τ≠0) (n : c≠0)

include lo a b k n

theorem norm4 :
    -9*(μ*x/τ)*(H/(A*B))+((μ^3*c)⁻¹/τ)*(μ^4*(27*raw4 V W P O t 0 s r)/(A*B))=0 := by
  linear_combination (norm := (field_simp;ring)) (μ*27/(τ*A*B*c))*lo.r4

omit b [CharZero K] in
theorem norm5 :
    6*(μ^2*s/A/τ)+((μ^3*c)⁻¹/τ)*(μ^5*(3*raw5 V W P L O t 0 s)/A)=0 := by
  linear_combination (norm := (field_simp;ring)) (μ^2*3/(τ*A*c))*lo.r5

theorem norm6 :
    6*(μ^2*r/B/τ)-(μ*A*V 6)*(μ*x/τ)*(H/(A*B))+
      ((μ^3*c)⁻¹/τ)*(μ^5*(3*raw6 T V W P L O t 0 s r)/B)=0 := by
  linear_combination (norm := (field_simp;ring)) (μ^2*3/(τ*B*c))*lo.r6

theorem norm7 :
    -144*((z.a/A)*(μ^2*r/B/τ)+(z.b/B)*(μ^2*s/A/τ))+
      3*(μ*Y 30*V 6)*(μ*x/τ)*(H/(A*B))-12*(μ*V 4)*(μ*x/τ)*(H/(A*B))+
      36*(μ*x/τ)*(μ*J/(A*B))-6*(μ*x)*(μ*x/τ)*(H/(A*B))+
      2*((μ^3*c)⁻¹/τ)*(μ^5*(18*raw7 Y T V W P L O t 0 s r)/(A*B))=0 := by
  linear_combination (norm := (field_simp;ring)) (μ^2*36/(τ*A*B*c))*lo.r7

omit b [CharZero K] in
theorem norm8 :
    μ*x/τ*((μ^2*(3*Upper.c1 V W L)/A)+μ*x*(μ*(3*Upper.c2 V W L)/A)-
      24*(z.a/A)*(μ*x)^2-3*(μ^2*s/A))+
      3*(μ*z.f/A)*(μ^2*(u-2*t)/τ)+6*(μ^2*s/A/τ)*(μ*Final.termM6 V)+
      ((μ^3*c)⁻¹/τ)*(μ^6*(3*Final.row6 T V W P L O t 0 s)/A)=0 := by
  linear_combination (norm := (field_simp;ring)) (μ^3*3/(τ*A*c))*lo.r8

theorem norm9 :
    3*(μ*x/τ)*((μ^2*(3*Upper.d1 V W P L)/B)+μ*x*(μ*(3*Upper.d2 V W L)/B)-
      24*(z.b/B)*(μ*x)^2-3*(μ^2*r/B))+
      9*(μ*z.g/B)*(μ^2*(u-2*t)/τ)+18*(μ^2*r/B/τ)*(μ*V 4)+
      18*(μ^2*s/A/τ)*(μ*A*Final.termM5 V/B)-3*(μ*x/τ)*(H/(A*B))*(μ^2*A*V 2)+
      ((μ^3*c)⁻¹/τ)*(μ^6*(9*Final.row5 T V W P L O t 0 s r)/B)=0 := by
  linear_combination (norm := (field_simp;ring)) (μ^3*9/(τ*B*c))*lo.r9

#print axioms norm4
#print axioms norm5
#print axioms norm6
#print axioms norm7
#print axioms norm8
#print axioms norm9
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector.Derivatives


namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare IsDedekindDomain
open MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 22000
set_option synthInstance.maxHeartbeats 180000

local instance insidePeakEightCompensate1 : Algebra PencilField PencilSource := pencilAlgebra familyTwo familyTwo_injective
local instance insidePeakEightCompensate2 : Algebra PencilBase PencilSource := pencilBaseAlgebra familyTwo familyTwo_injective
local instance insidePeakEightCompensate3 : IsScalarTower PencilBase PencilField PencilSource := pencilTower familyTwo familyTwo_injective
local instance insidePeakEightCompensate4 : Module.Finite PencilField PencilSource := actualPencilFinite familyTwo familyTwo_injective
local instance insidePeakEightCompensate5 : Algebra.IsSeparable PencilField PencilSource := inferInstance
local instance insidePeakEightCompensate6 : Module.IsTorsionFree PencilBase PencilSource :=
  .trans_faithfulSMul PencilBase PencilField PencilSource
local notation "C₂" => SecondOriginalIntegral
local instance insidePeakEightCompensate7 : IsDedekindDomain C₂ :=
  IsIntegralClosure.isDedekindDomain PencilBase PencilField PencilSource C₂
local instance insidePeakEightCompensate8 : IsFractionRing C₂ PencilSource :=
  integralClosure.isFractionRing_of_finite_extension PencilField PencilSource


open MultiplicationBudget.PencilTwist
open MultiplicationBudget.PencilTwist.Terminal SecondPole
local instance insidePeakEightCompensate9 (R : Type) [CommRing R] [Algebra ℚ R] : Algebra ℚ (DualNumber R) := secondDualRatAlgebra R

open IsLocalRing SecondPole.Sector
variable {q : SecondActualPrime} {d : OcticFrame q}
local notation "Z" => secondOriginalEvenRow
local notation "Y" => secondOriginalOddRow
local notation "μ" => secondOriginalEvenRow.d⁻¹
local notation "ι" => primeToField (secondIdeal q)
local notation "ρ" => residue (secondDVR q)
local notation "ν" => secondV q

open SecondWide

/-- Divide all six c-linear equations by the same projective scale,
then take residue. The denominator may be any of the five displacements. -/
theorem OcticDirection.For.tangent {p : OcticDirection q} {w : Sector.Point (secondK q)}
    (k : p.For d) (h : d.Valid μ μ) (n : (Z).c≠0)
    (m : OcticMotion d w) (j : OcticIntercept d w) (l : Center w)
    (x : DispRed q (μ*(Z).x) 0) : Tangent w p.X p.U p.D p.S p.R := by
  have lo := second_octic_derivatives
  have a := h.na
  have b := h.nb
  have z := k.ne
  have d2 := DispRed.digit q 2
  have d3 := DispRed.digit q 3
  have d6 := DispRed.digit q 6
  have d9 := DispRed.digit q 9
  have d18 := DispRed.digit q 18
  have d24 := DispRed.digit q 24
  refine ⟨k.live,?_,?_,?_,?_,?_,?_⟩
  · have y := (((d9.neg.mul k.x).mul m.H).add (k.c.mul j.r4)).vanish
      (lo.norm4 («μ»:=μ) a b z n)
    exact y
  · exact ((d6.mul k.s).add (k.c.mul j.r5)).vanish (lo.norm5 («μ»:=μ) a z n)
  · have y := (((d6.mul k.r).sub ((m.v6.mul k.x).mul m.H)).add (k.c.mul j.r6)).vanish
      (lo.norm6 («μ»:=μ) a b z n)
    linear_combination y
  · have core := (DispRed.digit q 144).neg.mul ((m.a.mul k.r).add (m.b.mul k.s))
    have y30 := (((d3.mul m.y).mul k.x).mul m.H)
    have v4 := ((((DispRed.digit q 12).mul m.v4).mul k.x).mul m.H)
    have sl := (((DispRed.digit q 36).mul k.x).mul m.J)
    have quad := (((d6.mul x).mul k.x).mul m.H)
    have y := (((((core.add y30).sub v4).add sl).sub quad).add ((d2.mul k.c).mul j.r7)).vanish
      (lo.norm7 («μ»:=μ) a b z n)
    linear_combination y/2
  · have top := ((j.rA1.add (x.mul j.rA2)).sub ((d24.mul m.a).mul (x.pow 2))).sub (d3.mul m.s)
    have first := (k.x.mul top).add ((d3.mul m.f).mul k.u)
    have y := ((first.add ((d6.mul k.s).mul m.m6)).add (k.c.mul j.r8)).vanish
      (lo.norm8 («μ»:=μ) a z n)
    rw [l.s] at y
    linear_combination y
  have top := ((j.rB1.add (x.mul j.rB2)).sub ((d24.mul m.b).mul (x.pow 2))).sub (d3.mul m.r)
  have first := ((d3.mul k.x).mul top).add ((d9.mul m.g).mul k.u)
  have pair := (first.add ((d18.mul k.r).mul m.v4)).add ((d18.mul k.s).mul m.m5)
  have err := (((d3.mul k.x).mul m.H).mul m.v2)
  have y := ((pair.sub err).add (k.c.mul j.r9)).vanish (lo.norm9 («μ»:=μ) a b z n)
  rw [l.r] at y
  linear_combination y

#print axioms OcticDirection.For.tangent

end
end MultiplicationBudget.BReflection.Semilinear


namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare IsDedekindDomain
open MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 22000
set_option synthInstance.maxHeartbeats 180000

local instance insidePeakEightConstantEnd1 : Algebra PencilField PencilSource := pencilAlgebra familyTwo familyTwo_injective
local instance insidePeakEightConstantEnd2 : Algebra PencilBase PencilSource := pencilBaseAlgebra familyTwo familyTwo_injective
local instance insidePeakEightConstantEnd3 : IsScalarTower PencilBase PencilField PencilSource := pencilTower familyTwo familyTwo_injective
local instance insidePeakEightConstantEnd4 : Module.Finite PencilField PencilSource := actualPencilFinite familyTwo familyTwo_injective
local instance insidePeakEightConstantEnd5 : Algebra.IsSeparable PencilField PencilSource := inferInstance
local instance insidePeakEightConstantEnd6 : Module.IsTorsionFree PencilBase PencilSource :=
  .trans_faithfulSMul PencilBase PencilField PencilSource
local notation "C₂" => SecondOriginalIntegral
local instance insidePeakEightConstantEnd7 : IsDedekindDomain C₂ :=
  IsIntegralClosure.isDedekindDomain PencilBase PencilField PencilSource C₂
local instance insidePeakEightConstantEnd8 : IsFractionRing C₂ PencilSource :=
  integralClosure.isFractionRing_of_finite_extension PencilField PencilSource


open MultiplicationBudget.PencilTwist
open MultiplicationBudget.PencilTwist.Terminal SecondPole
local instance insidePeakEightConstantEnd9 (R : Type) [CommRing R] [Algebra ℚ R] : Algebra ℚ (DualNumber R) := secondDualRatAlgebra R

open IsLocalRing SecondPole.Sector
variable {q : SecondActualPrime} {d : OcticFrame q}
local notation "Z" => secondOriginalEvenRow
local notation "Y" => secondOriginalOddRow
local notation "μ" => secondOriginalEvenRow.d⁻¹
local notation "ι" => primeToField (secondIdeal q)
local notation "ρ" => residue (secondDVR q)
local notation "ν" => secondV q


/-- A pole in μ³c over a finite μ²t would produce a nonzero tangent
satisfying both the original equations and the compensated minors. -/
theorem OcticFrame.Valid.constant_bound (h : d.Valid μ μ)
    (ho : Odd (secondInertia q)) (t : secondDVR q)
    (ht : ι t=μ^2*(Z).t) : ν (μ^3*(Z).c)≤1 := by
  by_contra! hc
  obtain ⟨center,_,x,_,ex,_,x0,_⟩ := h.center ho t ht hc
  have n : (Z).c≠0 := by
    intro k
    rw [k,mul_zero,map_zero] at hc
    exact (not_lt_of_ge zero_le_one) hc
  obtain ⟨w,k⟩ := OcticDirection.select d hc
  have xe : DispRed q (μ*(Z).x) 0 := (DispRed.fromDVR (q:=q) ex).via rfl x0
  exact h.vertical_impossible ho t ht hc
    (k.tangent h n (h.motion t ht) (h.intercept t ht) center xe)

theorem second_octic_c_bound (hq : secondGood q) (ho : Odd (secondInertia q))
    (p : secondEightPeak q) (ht : ν (Z).t≤ν (Z).d^2)
    (hs : ν (Z).s^2<ν (Z).d^5) : ν (Z).c≤ν (Z).d^3 := by
  have dp := zero_lt_one.trans p.1
  have bt : ν (μ^2*(Z).t)≤1 := by
    rw [map_mul,map_pow,map_inv₀,inv_pow,inv_mul_le_one₀ (pow_pos dp 2)]
    exact ht
  obtain ⟨t,et⟩ := (second_scalar_local_iff q _).mpr bt
  obtain ⟨d,h⟩ := (OcticScale.finite p hs).select hq
  have e := h.constant_bound ho t et
  rwa [map_mul,map_pow,map_inv₀,inv_pow,inv_mul_le_one₀ (pow_pos dp 3)] at e

#print axioms OcticFrame.Valid.constant_bound
#print axioms second_octic_c_bound

end
end MultiplicationBudget.BReflection.Semilinear
