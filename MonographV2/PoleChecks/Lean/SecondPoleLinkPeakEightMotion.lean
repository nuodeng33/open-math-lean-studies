import SecondPoleLinkPeakEightTangent
import SecondPoleLinkPeakEightRegions
import SecondPoleLinkPeakExtraOcticSpeed

namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare IsDedekindDomain
open MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 22000
set_option synthInstance.maxHeartbeats 180000

local instance insidePeakEightDirections1 : Algebra PencilField PencilSource := pencilAlgebra familyTwo familyTwo_injective
local instance insidePeakEightDirections2 : Algebra PencilBase PencilSource := pencilBaseAlgebra familyTwo familyTwo_injective
local instance insidePeakEightDirections3 : IsScalarTower PencilBase PencilField PencilSource := pencilTower familyTwo familyTwo_injective
local instance insidePeakEightDirections4 : Module.Finite PencilField PencilSource := actualPencilFinite familyTwo familyTwo_injective
local instance insidePeakEightDirections5 : Algebra.IsSeparable PencilField PencilSource := inferInstance
local instance insidePeakEightDirections6 : Module.IsTorsionFree PencilBase PencilSource :=
  .trans_faithfulSMul PencilBase PencilField PencilSource
local notation "C₂" => SecondOriginalIntegral
local instance insidePeakEightDirections7 : IsDedekindDomain C₂ :=
  IsIntegralClosure.isDedekindDomain PencilBase PencilField PencilSource C₂
local instance insidePeakEightDirections8 : IsFractionRing C₂ PencilSource :=
  integralClosure.isFractionRing_of_finite_extension PencilField PencilSource


open MultiplicationBudget.PencilTwist
open MultiplicationBudget.PencilTwist.Terminal SecondPole
local instance insidePeakEightDirections9 (R : Type) [CommRing R] [Algebra ℚ R] : Algebra ℚ (DualNumber R) := secondDualRatAlgebra R

open IsLocalRing SecondPole.Sector
variable {q : SecondActualPrime} {d : OcticFrame q}
local notation "Z" => secondOriginalEvenRow
local notation "Y" => secondOriginalOddRow
local notation "μ" => secondOriginalEvenRow.d⁻¹
local notation "ι" => primeToField (secondIdeal q)
local notation "ρ" => residue (secondDVR q)
local notation "ν" => secondV q


/-- The common denominator τ is selected over all five components.
The zero tuple is forbidden by selection, even when the displacement
in the parameter c is too small to detect. -/
structure OcticDirection (q : SecondActualPrime) where
  τ : PencilSource
  X : secondK q
  U : secondK q
  D : secondK q
  S : secondK q
  R : secondK q

structure OcticDirection.For (w : OcticDirection q) (d : OcticFrame q) : Prop where
  ne : w.τ≠0
  live : ¬(w.X=0 ∧ w.U=0 ∧ w.D=0 ∧ w.S=0 ∧ w.R=0)
  x : DispRed q (μ*(Z).x/w.τ) w.X
  u : DispRed q (μ^2*((Z).u-2*(Z).t)/w.τ) w.U
  c : DispRed q ((μ^3*(Z).c)⁻¹/w.τ) w.D
  s : DispRed q (μ^2*(Z).s/d.A/w.τ) w.S
  r : DispRed q (μ^2*(Y).r/d.B/w.τ) w.R

theorem OcticDirection.select (d : OcticFrame q) (hc : 1<ν (μ^3*(Z).c)) :
    ∃ w : OcticDirection q, w.For d := by
  let u : Fin 5→PencilSource := ![μ*(Z).x,μ^2*((Z).u-2*(Z).t),(μ^3*(Z).c)⁻¹,μ^2*(Z).s/d.A,μ^2*(Y).r/d.B]
  have h : ∃ j, u j≠0 := ⟨2,inv_ne_zero ((ν).pos_iff.mp (zero_lt_one.trans hc))⟩
  obtain ⟨τ,w,k,e,⟨j,l⟩,_⟩ :=
    select_column ν ι (primeToField_injective (secondIdeal q)) (second_scalar_local_iff q) u h
  have red (m : Fin 5) := DispRed.fromDVR (q:=q) (e m)
  refine ⟨⟨τ,ρ (w 0),ρ (w 1),ρ (w 2),ρ (w 3),ρ (w 4)⟩,k,?_,red 0,red 1,red 2,red 3,red 4⟩
  rintro ⟨a,b,c,f,g⟩
  apply l
  fin_cases j
  · exact a
  · exact b
  · exact c
  · exact f
  · exact g

#print axioms OcticDirection
#print axioms OcticDirection.For
#print axioms OcticDirection.select

end
end MultiplicationBudget.BReflection.Semilinear


namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare IsDedekindDomain
open MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 22000
set_option synthInstance.maxHeartbeats 180000

local instance insidePeakEightZero1 : Algebra PencilField PencilSource := pencilAlgebra familyTwo familyTwo_injective
local instance insidePeakEightZero2 : Algebra PencilBase PencilSource := pencilBaseAlgebra familyTwo familyTwo_injective
local instance insidePeakEightZero3 : IsScalarTower PencilBase PencilField PencilSource := pencilTower familyTwo familyTwo_injective
local instance insidePeakEightZero4 : Module.Finite PencilField PencilSource := actualPencilFinite familyTwo familyTwo_injective
local instance insidePeakEightZero5 : Algebra.IsSeparable PencilField PencilSource := inferInstance
local instance insidePeakEightZero6 : Module.IsTorsionFree PencilBase PencilSource :=
  .trans_faithfulSMul PencilBase PencilField PencilSource
local notation "C₂" => SecondOriginalIntegral
local instance insidePeakEightZero7 : IsDedekindDomain C₂ :=
  IsIntegralClosure.isDedekindDomain PencilBase PencilField PencilSource C₂
local instance insidePeakEightZero8 : IsFractionRing C₂ PencilSource :=
  integralClosure.isFractionRing_of_finite_extension PencilField PencilSource


open MultiplicationBudget.PencilTwist
open MultiplicationBudget.PencilTwist.Terminal SecondPole
local instance insidePeakEightZero9 (R : Type) [CommRing R] [Algebra ℚ R] : Algebra ℚ (DualNumber R) := secondDualRatAlgebra R

open IsLocalRing SecondPole.Sector
variable {q : SecondActualPrime} {d : OcticFrame q}
local notation "Z" => secondOriginalEvenRow
local notation "Y" => secondOriginalOddRow
local notation "μ" => secondOriginalEvenRow.d⁻¹
local notation "ι" => primeToField (secondIdeal q)
local notation "ρ" => residue (secondDVR q)
local notation "ν" => secondV q

open SecondWide

/-- At c=0 the residual equations need not vanish. Their reductions
after division by the two column scales are exactly the constant
terms that will enter the first order equations. -/
structure OcticIntercept (d : OcticFrame q) (w : Sector.Point (secondK q)) : Prop where
  r4 : DispRed q (μ^4*(27*raw4 preV preW preP preO (Z).t 0 (Z).s (Y).r)/(d.A*d.B)) (value4 w)
  r5 : DispRed q (μ^5*(3*raw5 preV preW preP preL preO (Z).t 0 (Z).s)/d.A) (value5 w)
  r6 : DispRed q (μ^5*(3*raw6 preT preV preW preP preL preO (Z).t 0 (Z).s (Y).r)/d.B) (value6 w)
  r7 : DispRed q (μ^5*(18*raw7 preY preT preV preW preP preL preO (Z).t 0 (Z).s (Y).r)/(d.A*d.B)) (value7 w)
  r8 : DispRed q (μ^6*(3*Final.row6 preT preV preW preP preL preO (Z).t 0 (Z).s)/d.A) (value8 w)
  r9 : DispRed q (μ^6*(9*Final.row5 preT preV preW preP preL preO (Z).t 0 (Z).s (Y).r)/d.B) (value9 w)
  rA1 : DispRed q (μ^2*(3*Upper.c1 preV preW preL)/d.A) (valueA1 w)
  rA2 : DispRed q (μ*(3*Upper.c2 preV preW preL)/d.A) (valueA2 w)
  rB1 : DispRed q (μ^2*(3*Upper.d1 preV preW preP preL)/d.B) (valueB1 w)
  rB2 : DispRed q (μ*(3*Upper.d2 preV preW preL)/d.B) (valueB2 w)

theorem OcticFrame.Valid.intercept (h : d.Valid μ μ)
    (t : secondDVR q) (ht : ι t=μ^2*(Z).t) :
    OcticIntercept d (Sector.Point.map ρ (d.point t 0 1)) := by
  have hd : ι 1=μ*(Z).d := by rw [map_one,inv_mul_cancel₀ (OcticScale.pole h.scale.peak).1]
  have hz : ι 0=μ^3*0 := by rw [map_zero,mul_zero]
  have ew := h.point t 0 1 ht hz hd
  have ap := h.radius t 0 ht hz
  obtain ⟨ab,k⟩ := h.data
  obtain ⟨b,l,a⟩ := h.low ((second_scalar_local_iff q _).mp ⟨_,ht⟩)
    ((second_scalar_local_iff q _).mp ⟨_,hz⟩)
  constructor
  · have j := observe4 h.na h.nb ap ab l k b
    rw [←ew,←map4] at j
    rw [←map4]
    exact DispRed.near j
  · have j := observe5 h.na h.nb ap ab (le_max_right _ _) l k b
    rw [←ew,←map5] at j
    rw [←map5]
    exact DispRed.near j
  · have j := observe6 h.na h.nb ap ab (le_max_left _ _) l k b
    rw [←ew,←map6] at j
    rw [←map6]
    exact DispRed.near j
  · have j := observe7 h.na h.nb ap ab l k b
    rw [←ew,←map7] at j
    rw [←map7]
    exact DispRed.near j
  · have j := observe8 h.na h.nb ap ab (le_max_right _ _) a l k b
    rw [←ew,←map8] at j
    rw [←map8]
    exact DispRed.near j
  · have j := observe9 h.na h.nb ap ab (le_max_left _ _) a l k b
    rw [←ew,←map9] at j
    rw [←map9]
    exact DispRed.near j
  · have j := estimateA1 h.na h.nb k ap ab (le_max_right _ _)
    rw [←ew,←mapA1] at j
    rw [←mapA1]
    exact DispRed.near j
  · have j := estimateA2 h.na h.nb k ap ab (le_max_right _ _)
    rw [←ew,←mapA2,pow_one] at j
    rw [←mapA2]
    exact DispRed.near j
  · have j := estimateB1 h.na h.nb k ap ab (le_max_left _ _)
    rw [←ew,←mapB1] at j
    rw [←mapB1]
    exact DispRed.near j
  · have j := estimateB2 h.na h.nb k ap ab (le_max_left _ _)
    rw [←ew,←mapB2,pow_one] at j
    rw [←mapB2]
    exact DispRed.near j

#print axioms OcticIntercept
#print axioms OcticFrame.Valid.intercept

end
end MultiplicationBudget.BReflection.Semilinear


namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare IsDedekindDomain
open MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 22000
set_option synthInstance.maxHeartbeats 180000

local instance insidePeakEightMotion1 : Algebra PencilField PencilSource := pencilAlgebra familyTwo familyTwo_injective
local instance insidePeakEightMotion2 : Algebra PencilBase PencilSource := pencilBaseAlgebra familyTwo familyTwo_injective
local instance insidePeakEightMotion3 : IsScalarTower PencilBase PencilField PencilSource := pencilTower familyTwo familyTwo_injective
local instance insidePeakEightMotion4 : Module.Finite PencilField PencilSource := actualPencilFinite familyTwo familyTwo_injective
local instance insidePeakEightMotion5 : Algebra.IsSeparable PencilField PencilSource := inferInstance
local instance insidePeakEightMotion6 : Module.IsTorsionFree PencilBase PencilSource :=
  .trans_faithfulSMul PencilBase PencilField PencilSource
local notation "C₂" => SecondOriginalIntegral
local instance insidePeakEightMotion7 : IsDedekindDomain C₂ :=
  IsIntegralClosure.isDedekindDomain PencilBase PencilField PencilSource C₂
local instance insidePeakEightMotion8 : IsFractionRing C₂ PencilSource :=
  integralClosure.isFractionRing_of_finite_extension PencilField PencilSource


open MultiplicationBudget.PencilTwist
open MultiplicationBudget.PencilTwist.Terminal SecondPole
local instance insidePeakEightMotion9 (R : Type) [CommRing R] [Algebra ℚ R] : Algebra ℚ (DualNumber R) := secondDualRatAlgebra R

open IsLocalRing SecondPole.Sector
variable {q : SecondActualPrime} {d : OcticFrame q}
local notation "Z" => secondOriginalEvenRow
local notation "Y" => secondOriginalOddRow
local notation "μ" => secondOriginalEvenRow.d⁻¹
local notation "ι" => primeToField (secondIdeal q)
local notation "ρ" => residue (secondDVR q)
local notation "ν" => secondV q

open SecondWide

structure OcticMotion (d : OcticFrame q) (w : Sector.Point (secondK q)) : Prop where
  a : DispRed q (secondUpperRaw.a/d.A) w.a
  b : DispRed q (secondUpperRaw.b/d.B) w.b
  f : DispRed q (μ*secondUpperRaw.f/d.A) w.f
  g : DispRed q (μ*secondUpperRaw.g/d.B) w.g
  s : DispRed q (μ^2*(Z).s/d.A) w.s
  r : DispRed q (μ^2*(Y).r/d.B) w.r
  H : DispRed q (secondFiniteActualH.snd/(d.A*d.B)) (Sector.head w)
  J : DispRed q (μ*secondFiniteActualH1.snd/(d.A*d.B)) (-Sector.extra w-Sector.head w)
  m6 : DispRed q (μ*Final.termM6 preV) (-2)
  m5 : DispRed q (μ*d.A*Final.termM5 preV/d.B) (-2*w.P*w.a)
  v4 : DispRed q (μ*preV 4) (-2)
  v6 : DispRed q (μ*d.A*preV 6) 0
  v2 : DispRed q (μ^2*d.A*preV 2) 0
  y : DispRed q (μ*preY 30*preV 6) 0

theorem OcticFrame.Valid.motion (h : d.Valid μ μ) (t : secondDVR q)
    (ht : ι t=μ^2*(Z).t) : OcticMotion d (Sector.Point.map ρ (d.point t 0 1)) := by
  let w := Sector.Point.map ρ (d.point t 0 1)
  have hz : ι 0=μ^3*0 := by rw [map_zero,mul_zero]
  have eq := inv_mul_cancel₀ (OcticScale.pole h.scale.peak).1
  have m : DispRed q (-2) (-2) := (DispRed.digit q 2).neg
  have a : DispRed q (secondUpperRaw.a/d.A) w.a :=
    DispRed.fromDVR (q:=q) (y:=d.a 0) (h.upper 0)
  have p : DispRed q (μ*(-secondUpperRaw.y 29/8)*d.A^2/d.B) w.P :=
    DispRed.fromDVR (q:=q) (y:=d.b 3) (h.lower 3)
  have hh : DispRed q (secondFiniteActualH.snd/(d.A*d.B)) (Sector.head w) := by
    have v := DispRed.fromDVR (q:=q) h.recover.1
    exact v.via rfl (by
      simp only [OcticFrame.topH,w,Sector.head,Sector.Point.map,OcticFrame.point,
        map_add,map_mul,map_ofNat])
  obtain ⟨j,j₀,j₁⟩ := h.slope
  have jj : DispRed q (μ*secondOcticSlope/(d.A*d.B)) (-Sector.extra w) :=
    (DispRed.fromDVR (q:=q) j₀).via rfl j₁
  obtain ⟨a6,a2,y,v4,m6⟩ := h.data.2.velocity (le_max_left _ _) eq
  have m5 := h.data.2.odd_velocity (h.radius t 0 ht hz)
  refine ⟨a,DispRed.fromDVR (q:=q) (y:=d.b 0) (h.lower 0),
    DispRed.fromDVR (q:=q) (y:=d.a 1) (h.upper 1),
    DispRed.fromDVR (q:=q) (y:=d.b 1) (h.lower 1),
    DispRed.fromDVR (q:=q) (y:=d.a 2) (by rw [sq];exact h.upper 2),
    DispRed.fromDVR (q:=q) (y:=d.b 2) (by rw [sq];exact h.lower 2),
    hh,?_,m.approx m6,((m.mul p).mul a).approx m5,m.approx v4,
    DispRed.small a6,DispRed.small a2,DispRed.small y⟩
  apply (jj.sub hh).via _ rfl
  rw [secondOcticSlope,mul_add,←mul_assoc,eq,one_mul,add_div,add_sub_cancel_right]

#print axioms OcticMotion
#print axioms OcticFrame.Valid.motion

end
end MultiplicationBudget.BReflection.Semilinear
