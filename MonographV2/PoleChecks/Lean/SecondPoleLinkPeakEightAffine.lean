import SecondPoleLinkPeakEightAlpha
import SecondPoleLinkPeakEightSystem
import SecondPoleLinkPeakExtraOcticFactorsB
import SecondPoleLinkPeakExtraOcticFactorsM
import FirstPeakOcticMatrix
import SecondPoleLinkPeakEightBounded
import FirstPeakOcticRankAffine

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector
open Polynomial OrderedB BRowBridge Window
noncomputable section
set_option maxHeartbeats 3400000
set_option maxRecDepth 24000
variable {K : Type} [Field K] {S : K≃+*K}

variable {R Γ : Type} [CommRing R] [IsLocalRing R] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation K Γ) (i : R →+* K) (hi : Function.Injective i)
    (hv : ∀ x, (∃ a, i a=x) ↔ v x≤1)
local notation "ρ" => IsLocalRing.residue R

include hi hv in
theorem finite_row (μ x u A c₀ c₁ c₂ a f s : K)
    (X U V a' f' s' C₀ C₁ C₂ : R) (na : A≠0)
    (e0 : v (μ^3*c₀/A-i C₀)<1) (e1 : v (μ^2*c₁/A-i C₁)<1) (e2 : v (μ^1*c₂/A-i C₂)<1)
    (hx : i X=μ*x) (hu : i U=i V*(μ^2*u))
    (ha : i a'=a/A) (hf : i f'=μ*f/A) (hs : i s'=μ^2*s/A)
    (row : c₀+x*c₁+x^2*c₂+x^3*a+f*u-x*s=0) :
    ρ V*(ρ C₀+ρ X*ρ C₁+(ρ X)^2*ρ C₂+(ρ X)^3*ρ a'-ρ X*ρ s')+ρ U*ρ f'=0 := by
  let D := μ^3*c₀/A-i C₀+i X*(μ^2*c₁/A-i C₁)+(i X)^2*(μ^1*c₂/A-i C₂)
  let y := V*(C₀+X*C₁+X^2*C₂+X^3*a'-X*s')+U*f'
  have hX : v (i X)≤1 := (hv _).mp ⟨X,rfl⟩
  have hV : v (i V)≤1 := (hv _).mp ⟨V,rfl⟩
  have k : v D<1 := by
    refine v.map_add_lt (v.map_add_lt e0 ?_) ?_
    · rw [map_mul]
      exact (mul_le_of_le_one_left zero_le hX).trans_lt e1
    rw [map_mul,map_pow]
    exact (mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le hX)).trans_lt e2
  have m : i y= -(i V*D) := by
    simp only [y,D,map_mul,map_pow,map_sub,map_add,ha,hf,hs,hx,hu]
    linear_combination (norm := (field_simp;ring)) (i V*μ^3/A)*row
  have q := strict_zero v i hi hv y (by
    rw [m,v.map_neg,map_mul]
    exact (mul_le_of_le_one_left zero_le hV).trans_lt k)
  simpa only [y,map_mul,map_pow,map_add,map_sub] using q

#print axioms finite_row

structure Initial {R : Type} [CommRing R] (w : Point R) (X U V : R) : Prop where
  a : V*(valueA0 w+X*valueA1 w+X^2*valueA2 w+X^3*(-24*w.a)-X*(3*w.s))+U*(3*w.f)=0
  b : V*(valueB0 w+X*valueB1 w+X^2*valueB2 w+X^3*(-24*w.b)-X*(3*w.r))+U*(3*w.g)=0
  m : V*(valueM0 w+X*valueM1 w+X^2*valueM2 w+X^3*(1920*w.a*w.b-8*(120*w.a*w.b+w.n))-
      X*(-120*(w.a*w.r+w.b*w.s)))+
    U*(24*(-(w.a*w.Q+20*w.a^3*w.P+w.b*w.L)-(120*w.a*w.b+w.n))+
      72*(w.a*w.g+w.b*w.f)-12*w.e)=0

#print axioms Initial
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector

namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare IsDedekindDomain
open MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 22000
set_option synthInstance.maxHeartbeats 180000

local instance insidePeakEightFiniteRead1 : Algebra PencilField PencilSource := pencilAlgebra familyTwo familyTwo_injective
local instance insidePeakEightFiniteRead2 : Algebra PencilBase PencilSource := pencilBaseAlgebra familyTwo familyTwo_injective
local instance insidePeakEightFiniteRead3 : IsScalarTower PencilBase PencilField PencilSource := pencilTower familyTwo familyTwo_injective
local instance insidePeakEightFiniteRead4 : Module.Finite PencilField PencilSource := actualPencilFinite familyTwo familyTwo_injective
local instance insidePeakEightFiniteRead5 : Algebra.IsSeparable PencilField PencilSource := inferInstance
local instance insidePeakEightFiniteRead6 : Module.IsTorsionFree PencilBase PencilSource :=
  .trans_faithfulSMul PencilBase PencilField PencilSource
local notation "C₂" => SecondOriginalIntegral
local instance insidePeakEightFiniteRead7 : IsDedekindDomain C₂ :=
  IsIntegralClosure.isDedekindDomain PencilBase PencilField PencilSource C₂
local instance insidePeakEightFiniteRead8 : IsFractionRing C₂ PencilSource :=
  integralClosure.isFractionRing_of_finite_extension PencilField PencilSource


open MultiplicationBudget.PencilTwist
open MultiplicationBudget.PencilTwist.Terminal SecondPole
local instance insidePeakEightFiniteRead9 (R : Type) [CommRing R] [Algebra ℚ R] : Algebra ℚ (DualNumber R) := secondDualRatAlgebra R


open SecondPole.Window
variable {q : SecondActualPrime} {μ : PencilSource} {d : OcticFrame q}

theorem OcticFrame.Valid.radius (h : d.Valid μ μ)
    (t c : secondDVR q)
    {t₀ : PencilSource} (ht : primeToField (secondIdeal q) t=μ^2*t₀)
    {c₀ : PencilSource} (hc : primeToField (secondIdeal q) c=μ^3*c₀) :
    let z := secondOriginalEvenRow
    let v := secondV q
    Sector.Radius v μ (v d.A) (v d.B) secondUpperRaw t₀ c₀ z.s secondOriginalOddRow.r := by
  let v := secondV q
  let i := primeToField (secondIdeal q)
  have hv : ∀ x, (∃ a, i a=x) ↔ v x≤1 := second_scalar_local_iff q
  have ma : Sector.Margin (v μ) (v d.A) (v d.B) (v trueParam) :=
    ⟨pos_of_ne_zero ((_root_.map_ne_zero v).mpr h.na),pos_of_ne_zero ((_root_.map_ne_zero v).mpr h.nb),
      h.scale.less,h.small,secondAdic_trueParam_small q,h.param,h.aQ,h.bQ,h.bP⟩
  refine ⟨ma,h.data.2.scale.num,h.data.2.target,⟨h.boundA 0⟩,⟨h.boundB 0⟩,⟨h.boundA 1⟩,
    ⟨h.boundB 1⟩,⟨?_⟩,⟨?_⟩,⟨?_⟩,h.data.2.d,(hv _).mp ⟨t,ht⟩,(hv _).mp ⟨c,hc⟩⟩
  · rw [sq]
    exact h.boundA 2
  · rw [sq]
    exact h.boundB 2
  have e := h.mixed
  have three : v 3=1 := by simpa using secondAdic_nat_unit q 3 (by decide)
  rwa [second_upper_eta,mul_left_comm,map_mul,three,one_mul] at e

#print axioms OcticFrame.Valid.radius

end
end MultiplicationBudget.BReflection.Semilinear


namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare IsDedekindDomain
open MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 22000
set_option synthInstance.maxHeartbeats 180000

local instance insidePeakEightInitial1 : Algebra PencilField PencilSource := pencilAlgebra familyTwo familyTwo_injective
local instance insidePeakEightInitial2 : Algebra PencilBase PencilSource := pencilBaseAlgebra familyTwo familyTwo_injective
local instance insidePeakEightInitial3 : IsScalarTower PencilBase PencilField PencilSource := pencilTower familyTwo familyTwo_injective
local instance insidePeakEightInitial4 : Module.Finite PencilField PencilSource := actualPencilFinite familyTwo familyTwo_injective
local instance insidePeakEightInitial5 : Algebra.IsSeparable PencilField PencilSource := inferInstance
local instance insidePeakEightInitial6 : Module.IsTorsionFree PencilBase PencilSource :=
  .trans_faithfulSMul PencilBase PencilField PencilSource
local notation "C₂" => SecondOriginalIntegral
local instance insidePeakEightInitial7 : IsDedekindDomain C₂ :=
  IsIntegralClosure.isDedekindDomain PencilBase PencilField PencilSource C₂
local instance insidePeakEightInitial8 : IsFractionRing C₂ PencilSource :=
  integralClosure.isFractionRing_of_finite_extension PencilField PencilSource


open MultiplicationBudget.PencilTwist
open MultiplicationBudget.PencilTwist.Terminal SecondPole
local instance insidePeakEightInitial9 (R : Type) [CommRing R] [Algebra ℚ R] : Algebra ℚ (DualNumber R) := secondDualRatAlgebra R


theorem OcticFrame.Valid.integralA {q : SecondActualPrime} {d : OcticFrame q} {μ : PencilSource}
    (h : d.Valid μ μ) (D : secondDVR q)
    (eq : primeToField (secondIdeal q) D=μ*secondOriginalEvenRow.d)
    (t c X U V : secondDVR q)
    {t₀ : PencilSource} (ht : primeToField (secondIdeal q) t=μ^2*t₀)
    {c₀ : PencilSource} (hc : primeToField (secondIdeal q) c=μ^3*c₀)
    (hx : primeToField (secondIdeal q) X=μ*secondOriginalEvenRow.x)
    (hu : primeToField (secondIdeal q) U=primeToField (secondIdeal q) V*(μ^2*secondOriginalEvenRow.u)) :
    let r := IsLocalRing.residue (secondDVR q)
    let w := Sector.Point.map r (d.point t c D)
    r V*(Sector.valueA0 w+r X*Sector.valueA1 w+(r X)^2*Sector.valueA2 w+
      (r X)^3*(-24*w.a)-r X*(3*w.s))+r U*(3*w.f)=0 := by
  let i := primeToField (secondIdeal q)
  let v := secondV q
  let z := secondOriginalEvenRow
  let u := secondOriginalOddRow
  let w := d.point t c D
  have hi := primeToField_injective (secondIdeal q)
  have hv : ∀ x, (∃ a, i a=x) ↔ v x≤1 := second_scalar_local_iff q
  obtain ⟨ab,k⟩ := h.data
  have ap := h.radius t c ht hc
  have ew := h.point t c D ht hc eq
  have e0 := Sector.estimateA0 h.na h.nb k ap ab (le_max_right _ _)
  rw [←ew,←Sector.mapA0] at e0
  have e1 := Sector.estimateA1 h.na h.nb k ap ab (le_max_right _ _)
  rw [←ew,←Sector.mapA1] at e1
  have e2 := Sector.estimateA2 h.na h.nb k ap ab (le_max_right _ _)
  rw [←ew,←Sector.mapA2] at e2
  have a : i (-24*d.a 0)= -24*actualSecondShiftedA/d.A := by
    rw [map_mul,map_neg,map_ofNat,show i (d.a 0)=actualSecondShiftedA/d.A from h.upper 0,←mul_div_assoc]
  have f : i (3*d.a 1)=μ*(3*z.f)/d.A := by
    rw [map_mul,map_ofNat,show i (d.a 1)=μ*z.f/d.A from h.upper 1]
    ring
  have s : i (3*d.a 2)=μ^2*(3*z.s)/d.A := by
    rw [map_mul,map_ofNat,show i (d.a 2)=μ*μ*z.s/d.A from h.upper 2]
    ring
  have p := Sector.finite_row v i hi hv μ z.x z.u d.A _ _ _ _ _ _ X U V
    _ _ _ (Sector.valueA0 w) (Sector.valueA1 w) (Sector.valueA2 w) h.na e0 e1 e2 hx hu a f s
    (by
      have row := second_upper_original.1
      rw [show secondUpperRaw.a=actualSecondShiftedA from rfl,show secondUpperRaw.f=z.f from rfl] at row
      linear_combination 3*row)
  simp only [Sector.mapA0,Sector.mapA1,Sector.mapA2,map_mul,map_neg,map_ofNat] at p
  exact p

#print axioms OcticFrame.Valid.integralA

theorem OcticFrame.Valid.integralB {q : SecondActualPrime} {d : OcticFrame q} {μ : PencilSource}
    (h : d.Valid μ μ) (D : secondDVR q)
    (eq : primeToField (secondIdeal q) D=μ*secondOriginalEvenRow.d)
    (t c X U V : secondDVR q)
    {t₀ : PencilSource} (ht : primeToField (secondIdeal q) t=μ^2*t₀)
    {c₀ : PencilSource} (hc : primeToField (secondIdeal q) c=μ^3*c₀)
    (hx : primeToField (secondIdeal q) X=μ*secondOriginalEvenRow.x)
    (hu : primeToField (secondIdeal q) U=primeToField (secondIdeal q) V*(μ^2*secondOriginalEvenRow.u)) :
    let r := IsLocalRing.residue (secondDVR q)
    let w := Sector.Point.map r (d.point t c D)
    r V*(Sector.valueB0 w+r X*Sector.valueB1 w+(r X)^2*Sector.valueB2 w+
      (r X)^3*(-24*w.b)-r X*(3*w.r))+r U*(3*w.g)=0 := by
  let i := primeToField (secondIdeal q)
  let v := secondV q
  let z := secondOriginalEvenRow
  let u := secondOriginalOddRow
  let w := d.point t c D
  have hi := primeToField_injective (secondIdeal q)
  have hv : ∀ x, (∃ a, i a=x) ↔ v x≤1 := second_scalar_local_iff q
  obtain ⟨ab,k⟩ := h.data
  have ap := h.radius t c ht hc
  have ew := h.point t c D ht hc eq
  have e0 := Sector.estimateB0 h.na h.nb k ap ab (le_max_left _ _)
  rw [←ew,←Sector.mapB0] at e0
  have e1 := Sector.estimateB1 h.na h.nb k ap ab (le_max_left _ _)
  rw [←ew,←Sector.mapB1] at e1
  have e2 := Sector.estimateB2 h.na h.nb k ap ab (le_max_left _ _)
  rw [←ew,←Sector.mapB2] at e2
  have a : i (-24*d.b 0)= -24*secondFiniteShiftedB/d.B := by
    rw [map_mul,map_neg,map_ofNat,show i (d.b 0)=secondFiniteShiftedB/d.B from h.lower 0,←mul_div_assoc]
  have f : i (3*d.b 1)=μ*(3*u.g)/d.B := by
    rw [map_mul,map_ofNat,show i (d.b 1)=μ*u.g/d.B from h.lower 1]
    ring
  have s : i (3*d.b 2)=μ^2*(3*u.r)/d.B := by
    rw [map_mul,map_ofNat,show i (d.b 2)=μ*μ*u.r/d.B from h.lower 2]
    ring
  have p := Sector.finite_row v i hi hv μ z.x z.u d.B _ _ _ _ _ _ X U V
    _ _ _ (Sector.valueB0 w) (Sector.valueB1 w) (Sector.valueB2 w) h.nb e0 e1 e2 hx hu a f s
    (by
      have row := second_upper_original.2
      rw [show secondUpperRaw.b=secondFiniteShiftedB from rfl,show secondUpperRaw.g=u.g from rfl] at row
      linear_combination 3*row)
  simp only [Sector.mapB0,Sector.mapB1,Sector.mapB2,map_mul,map_neg,map_ofNat] at p
  exact p

#print axioms OcticFrame.Valid.integralB

theorem OcticFrame.Valid.initial {q : SecondActualPrime} {d : OcticFrame q} {μ : PencilSource}
    (h : d.Valid μ μ) (eq : μ*secondOriginalEvenRow.d=1)
    (t c X U V : secondDVR q)
    {t₀ : PencilSource} (ht : primeToField (secondIdeal q) t=μ^2*t₀)
    {c₀ : PencilSource} (hc : primeToField (secondIdeal q) c=μ^3*c₀)
    (hx : primeToField (secondIdeal q) X=μ*secondOriginalEvenRow.x)
    (hu : primeToField (secondIdeal q) U=primeToField (secondIdeal q) V*(μ^2*secondOriginalEvenRow.u)) :
    let r := IsLocalRing.residue (secondDVR q)
    Sector.Initial (Sector.Point.map r (d.point t c 1)) (r X) (r U) (r V) := by
  let i := primeToField (secondIdeal q)
  let v := secondV q
  let z := secondOriginalEvenRow
  let u := secondOriginalOddRow
  let w := d.point t c 1
  have hi := primeToField_injective (secondIdeal q)
  have hv : ∀ x, (∃ a, i a=x) ↔ v x≤1 := second_scalar_local_iff q
  obtain ⟨ab,k⟩ := h.data
  have ap := h.radius t c ht hc
  have ew := h.point t c 1 ht hc (by rw [map_one,eq])
  obtain ⟨chain,l,m⟩ := second_octic_mixed
  obtain ⟨J,j,y⟩ := h.slope
  obtain ⟨ha,hf,hs⟩ := h.links eq J j
  have e0 := Sector.estimateM0 h.na h.nb chain l k ap ab
  rw [←ew,←Sector.mapM0] at e0
  have e1 := Sector.estimateM1 h.na h.nb chain l k ap ab
  rw [←ew,←Sector.mapM1] at e1
  have e2 := Sector.estimateM2 h.na h.nb chain l k ap ab
  rw [←ew,←Sector.mapM2] at e2
  have p := Sector.finite_row v i hi hv μ z.x z.u (d.A*d.B) _ _ _ _
    (24*secondFiniteActualH1.snd+72*(actualSecondShiftedA*u.g+secondFiniteShiftedB*z.f)-
      12*(z.x*secondFiniteActualH.snd)) (-120*(actualSecondShiftedA*u.r+secondFiniteShiftedB*z.s))
    X U V d.linkA (d.linkF J) d.linkS (Sector.valueM0 w) (Sector.valueM1 w) (Sector.valueM2 w)
    (mul_ne_zero h.na h.nb) e0 e1 e2 hx hu ha hf hs (by linear_combination m)
  refine ⟨h.integralA 1 (by rw [map_one,eq]) t c X U V ht hc hx hu,h.integralB 1 (by rw [map_one,eq]) t c X U V ht hc hx hu,?_⟩
  simp only [Sector.mapM0,Sector.mapM1,Sector.mapM2,OcticFrame.linkA,OcticFrame.linkF,
    OcticFrame.linkS,OcticFrame.topH,map_mul,map_add,map_sub,map_neg,map_ofNat,y] at p
  exact p

#print axioms OcticFrame.Valid.initial


end
end MultiplicationBudget.BReflection.Semilinear


namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector
noncomputable section
set_option maxHeartbeats 3300000
set_option maxRecDepth 18000
open MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual
variable {K : Type} [Field K] [CharZero K] {w : Point K} {x v u : K}

theorem System.direct_matrix (z : System w) (h : Initial w x u v) (d : w.d=1)
    (p : w.P=0) (q : w.Q=0) (e : w.e=x*H w.a w.b w.n)
    (j : -H w.a w.b w.n*(x^2+6*x+6)/6+2*w.f*w.g/3-(x+2)*T w.b 0 w.L=0) :
    Matrix x w.t w.c v u w.a w.f w.s w.b w.g w.r w.n 0 w.L := by
  obtain ⟨k4,k5,k6,k7,k8,k9,k10⟩ := z
  obtain ⟨kA,kB,kM⟩ := h
  constructor
  · unfold H T at j
    linear_combination j
  · simp only [valueA0,valueA1,valueA2,d] at kA
    linear_combination kA/3
  · simp only [valueB0,valueB1,valueB2,d,p,q] at kB
    linear_combination kB/3
  · simp only [valueM0,valueM1,valueM2,d,p,q,e,H] at kM
    linear_combination kM/24
  · simp only [value4,d,p,q,e,H] at k4
    linear_combination k4/27
  · simp only [value5,d] at k5
    linear_combination k5/3
  · simp only [value6,d,p,q] at k6
    linear_combination k6/3
  · simp only [value7,d,p,q,e,H] at k7
    linear_combination k7/18
  · simp only [value8,d] at k8
    linear_combination k8/3
  · simp only [value9,d,p,q] at k9
    linear_combination k9/9
  · simp only [value10,d,p,q,e,H] at k10
    linear_combination k10/6

#print axioms System.direct_matrix

theorem System.swapped_matrix (z : System w) (h : Initial w x u v) (d : w.d=1)
    (l : w.L=0) (e : w.e=x*H w.b w.a w.n)
    (j : -H w.b w.a w.n*(x^2+6*x+6)/6+2*w.f*w.g/3-(x+2)*T w.a w.P w.Q=0) :
    Matrix x w.t w.c v u w.b w.g w.r w.a w.f w.s w.n w.P w.Q := by
  obtain ⟨k4,k5,k6,k7,k8,k9,k10⟩ := z
  obtain ⟨kA,kB,kM⟩ := h
  constructor
  · unfold H T at j
    linear_combination j
  · simp only [valueB0,valueB1,valueB2,d] at kB
    linear_combination kB/3
  · simp only [valueA0,valueA1,valueA2,d,l] at kA
    linear_combination kA/3
  · simp only [valueM0,valueM1,valueM2,d,l,e,H] at kM
    linear_combination kM/24
  · simp only [value4,d,l,e,H] at k4
    linear_combination k4/27
  · simp only [value6,d] at k6
    linear_combination k6/3
  · simp only [value5,d,l] at k5
    linear_combination k5/3
  · simp only [value7,d,l,e,H] at k7
    linear_combination k7/18
  · simp only [value9,d] at k9
    linear_combination k9/9
  · simp only [value8,d,l] at k8
    linear_combination k8/3
  · simp only [value10,d,l,e,H] at k10
    linear_combination k10/6

#print axioms System.swapped_matrix

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector


namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare IsDedekindDomain
open MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 22000
set_option synthInstance.maxHeartbeats 180000

local instance insidePeakEightAffine1 : Algebra PencilField PencilSource := pencilAlgebra familyTwo familyTwo_injective
local instance insidePeakEightAffine2 : Algebra PencilBase PencilSource := pencilBaseAlgebra familyTwo familyTwo_injective
local instance insidePeakEightAffine3 : IsScalarTower PencilBase PencilField PencilSource := pencilTower familyTwo familyTwo_injective
local instance insidePeakEightAffine4 : Module.Finite PencilField PencilSource := actualPencilFinite familyTwo familyTwo_injective
local instance insidePeakEightAffine5 : Algebra.IsSeparable PencilField PencilSource := inferInstance
local instance insidePeakEightAffine6 : Module.IsTorsionFree PencilBase PencilSource :=
  .trans_faithfulSMul PencilBase PencilField PencilSource
local notation "C₂" => SecondOriginalIntegral
local instance insidePeakEightAffine7 : IsDedekindDomain C₂ :=
  IsIntegralClosure.isDedekindDomain PencilBase PencilField PencilSource C₂
local instance insidePeakEightAffine8 : IsFractionRing C₂ PencilSource :=
  integralClosure.isFractionRing_of_finite_extension PencilField PencilSource


open MultiplicationBudget.PencilTwist
open MultiplicationBudget.PencilTwist.Terminal SecondPole
local instance insidePeakEightAffine9 (R : Type) [CommRing R] [Algebra ℚ R] : Algebra ℚ (DualNumber R) := secondDualRatAlgebra R


open MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual
open IsLocalRing
variable {q : SecondActualPrime} {d : OcticFrame q}

theorem OcticFrame.Valid.affine
    (h : d.Valid secondOriginalEvenRow.d⁻¹ secondOriginalEvenRow.d⁻¹)
    (ho : Odd (secondInertia q)) (t c : secondDVR q)
    (ht : primeToField (secondIdeal q) t=(secondOriginalEvenRow.d⁻¹)^2*secondOriginalEvenRow.t)
    (hc : primeToField (secondIdeal q) c=(secondOriginalEvenRow.d⁻¹)^3*secondOriginalEvenRow.c)
    (hx : secondV q (secondOriginalEvenRow.d⁻¹*secondOriginalEvenRow.x)≤1) :
    let r := residue (secondDVR q)
    let i := primeToField (secondIdeal q)
    ∃ X, i X=secondOriginalEvenRow.d⁻¹*secondOriginalEvenRow.x ∧
      Affine (r X) (r t) (r c) := by
  let z := secondOriginalEvenRow
  let μ := z.d⁻¹
  let r := residue (secondDVR q)
  let i := primeToField (secondIdeal q)
  let v := secondV q
  have hi := primeToField_injective (secondIdeal q)
  have hv : ∀ x, (∃ a, i a=x) ↔ v x≤1 := second_scalar_local_iff q
  have ed : μ*z.d=1 := inv_mul_cancel₀ (OcticScale.pole h.scale.peak).1
  have hd : i 1=μ*z.d := by rw [map_one,ed]
  let w := Sector.Point.map r (d.point t c 1)
  have system : Sector.System w := h.system t c 1 ht hc hd
  have unit : w.d=1 := map_one _
  rcases h.unit_head with ⟨e,_⟩|⟨X,hX,he,h0⟩
  · exact (e.not_ge hx).elim
  obtain ⟨U,V,b,k⟩ := Sector.projective v i hi hv (μ^2*z.u)
  have active : r V≠0 ∨ r U≠0 := by
    rcases k with e|⟨e,_⟩
    · exact Or.inl (by rw [e,map_one];exact one_ne_zero)
    exact Or.inr (by rw [e,map_one];exact one_ne_zero)
  have initial : Sector.Initial w (r X) (r U) (r V) := h.initial ed t c X U V ht hc hX b
  obtain ⟨n1,n2⟩ := second_octic_holes ho (r X)
  have n0 : (3*r t+3)^2≠30 := second_peak_no30 q ho _
  refine ⟨X,hX,?_⟩
  rcases h.orient ho with ⟨p,q0,ax,hH,hT,_⟩|⟨p,ax,hH,hT,_⟩
  · rw [hH] at he
    rw [hH,hT,map_one] at h0
    have m := system.direct_matrix initial unit p q0 he (by
      change -H (d.even 0) (d.odd 0) (d.odd 5)*((r X)^2+6*r X+6)/6+
        2*d.even 1*d.odd 1/3-(r X+2)*T (d.odd 0) 0 (d.even 3)=0
      linear_combination (norm := (simp only [OcticFrame.even,OcticFrame.odd];ring)) h0)
    exact (m.reduced active n0 n1 n2 ax).2.2.2.2
  rw [hH] at he
  rw [hH,hT,map_one] at h0
  have m := system.swapped_matrix initial unit p he (by
    change -H (d.odd 0) (d.even 0) (d.odd 5)*((r X)^2+6*r X+6)/6+
      2*d.even 1*d.odd 1/3-(r X+2)*T (d.even 0) (d.odd 3) (d.odd 4)=0
    linear_combination (norm := (simp only [OcticFrame.even,OcticFrame.odd];ring)) h0)
  exact (m.reduced active n0 n1 n2 ax).2.2.2.2

def secondOcticAffine (q : SecondActualPrime) : Prop :=
  let r := residue (secondDVR q)
  let i := primeToField (secondIdeal q)
  let z := secondOriginalEvenRow
  let μ := z.d⁻¹
  ∃ X t c : secondDVR q, i X=μ*z.x ∧ i t=μ^2*z.t ∧ i c=μ^3*z.c ∧
    Affine (r X) (r t) (r c)

/-- For bounded quartic and constant displacements the original second
pencil reaches the common two affine systems. -/
theorem second_octic_affine (hq : secondGood q) (ho : Odd (secondInertia q))
    (p : secondEightPeak q)
    (short : secondV q secondOriginalEvenRow.t≤secondV q secondOriginalEvenRow.d^2 →
      secondV q secondOriginalEvenRow.s^2<secondV q secondOriginalEvenRow.d^5)
    (ht : secondV q secondOriginalEvenRow.t≤secondV q secondOriginalEvenRow.d^2)
    (hc : secondV q secondOriginalEvenRow.c≤secondV q secondOriginalEvenRow.d^3) :
    secondOcticAffine q := by
  let z := secondOriginalEvenRow
  let v := secondV q
  let μ := z.d⁻¹
  let i := primeToField (secondIdeal q)
  have hv : ∀ x, (∃ a, i a=x) ↔ v x≤1 := second_scalar_local_iff q
  have dp := zero_lt_one.trans p.1
  have hx := second_eight_bounded_x q hq ho p short ht hc
  have bx : v (μ*z.x)≤1 := by
    unfold μ
    rw [map_mul,map_inv₀,inv_mul_le_one₀ dp]
    exact hx
  have bt : v (μ^2*z.t)≤1 := by
    unfold μ
    rw [map_mul,map_pow,map_inv₀,inv_pow,inv_mul_le_one₀ (pow_pos dp 2)]
    exact ht
  have bc : v (μ^3*z.c)≤1 := by
    unfold μ
    rw [map_mul,map_pow,map_inv₀,inv_pow,inv_mul_le_one₀ (pow_pos dp 3)]
    exact hc
  obtain ⟨t,et⟩ := (hv _).mpr bt
  obtain ⟨c,ec⟩ := (hv _).mpr bc
  obtain ⟨d,h⟩ := (OcticScale.finite p (short ht)).select hq
  obtain ⟨X,e,a⟩ := h.affine ho t c et ec bx
  exact ⟨X,t,c,e,et,ec,a⟩

#print axioms OcticFrame.Valid.affine
#print axioms secondOcticAffine
#print axioms second_octic_affine

end
end MultiplicationBudget.BReflection.Semilinear
