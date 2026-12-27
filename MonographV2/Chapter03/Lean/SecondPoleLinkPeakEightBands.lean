import SecondPoleLinkPeakExtraEightRates
import SecondPoleLinkPeakWideFrame

namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare IsDedekindDomain
open MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 22000
set_option synthInstance.maxHeartbeats 180000

local instance octicPeakEightSigns1 : Algebra PencilField PencilSource := pencilAlgebra familyTwo familyTwo_injective
local instance octicPeakEightSigns2 : Algebra PencilBase PencilSource := pencilBaseAlgebra familyTwo familyTwo_injective
local instance octicPeakEightSigns3 : IsScalarTower PencilBase PencilField PencilSource := pencilTower familyTwo familyTwo_injective
local instance octicPeakEightSigns4 : Module.Finite PencilField PencilSource := actualPencilFinite familyTwo familyTwo_injective
local instance octicPeakEightSigns5 : Algebra.IsSeparable PencilField PencilSource := inferInstance
local instance octicPeakEightSigns6 : Module.IsTorsionFree PencilBase PencilSource :=
  .trans_faithfulSMul PencilBase PencilField PencilSource
local notation "C₂" => SecondOriginalIntegral
local instance octicPeakEightSigns7 : IsDedekindDomain C₂ :=
  IsIntegralClosure.isDedekindDomain PencilBase PencilField PencilSource C₂
local instance octicPeakEightSigns8 : IsFractionRing C₂ PencilSource :=
  integralClosure.isFractionRing_of_finite_extension PencilField PencilSource


open MultiplicationBudget.PencilTwist
open MultiplicationBudget.PencilTwist.Terminal SecondPole
local instance octicPeakEightSigns9 (R : Type) [CommRing R] [Algebra ℚ R] : Algebra ℚ (DualNumber R) := secondDualRatAlgebra R

def secondEightMiddle (q : SecondActualPrime) : Prop :=
  let w := secondOriginalEvenRow
  EightMiddle (secondV q) w.a w.d w.f w.t w.c w.s

def secondEightFirst (μ : PencilSource) : Fin 4→PencilSource :=
  let w := secondOriginalEvenRow
  ![actualSecondShiftedA,μ*w.f,μ*(w.c/w.t^2)*w.s,μ*trueParam]

theorem second_quadratic_sign :
    fractionSign P31 secondOriginalEvenRow.s= -secondOriginalEvenRow.s := by
  let Y := AffineB.F secondOriginalDualSource
  let D := AffineB.twelfth secondOriginalDualSource
  let p := ((pOf Y D).coeff 10).fst
  have hp : fractionSign P31 p= -p := (actual_secondDivisions_graded.2.2.2 10).2
  change fractionSign P31 (algebraMap ℚ PencilSource (1/2) * -p)=
    -(algebraMap ℚ PencilSource (1/2) * -p)
  have hrat := map_algebra_rat (fractionSign P31).toRingHom (1/2)
  change fractionSign P31 (algebraMap ℚ PencilSource (1/2))=algebraMap ℚ PencilSource (1/2) at hrat
  rw [map_mul,hrat,map_neg,hp,neg_neg,mul_neg,neg_neg]

theorem second_eight_sign (q : SecondActualPrime) (hq : secondGood q) (h : secondEightMiddle q)
    (μ : PencilSource)
    (m : μ=secondOriginalEvenRow.t/secondOriginalEvenRow.c ∨
      μ=secondOriginalEvenRow.c/secondOriginalEvenRow.t^2) :
    let v := secondV q
    let z := secondOriginalEvenRow
    ∀ j, v (secondEightFirst μ j)≠1 ∧ v (secondEightFirst μ j)^2<v z.d := by
  let v := secondV q
  let z := secondOriginalEvenRow
  change EightMiddle v z.a z.d z.f z.t z.c z.s at h
  obtain ⟨small,_,f,s⟩ := h.major m
  change ∀ j, v (secondEightFirst μ j)≠1 ∧ v (secondEightFirst μ j)^2<v z.d
  have k := second_rate_invariant μ m
  have mu : v (μ*trueParam)<1 := by
    rw [map_mul]
    exact (mul_le_of_le_one_right zero_le (secondAdic_trueParam_small q).le).trans_lt small
  have odd {x : PencilSource} (e : fractionSign P31 x= -x) : v x≠1 :=
    fun qx=>(second_integral_odd_small q hq _ e qx.le).ne qx
  intro j
  fin_cases j
  · have e := second_shifted_a_control q
    refine ⟨fun u=>(actualSecondShiftedA_small q hq (e.2 u.le)).ne u,
      (pow_le_pow_left₀ zero_le e.1 2).trans_lt ?_⟩
    rcases max_choice (v z.a) (v trueParam) with a|a
    · rw [a]
      exact h.first
    rw [a]
    exact (pow_le_one₀ zero_le (secondAdic_trueParam_small q).le).trans_lt h.pole
  · refine ⟨odd (x:=μ*z.f) ?_,f⟩
    rw [map_mul,k,second_rate_sign.2.2,mul_neg]
  · refine ⟨odd (x:=μ*(z.c/z.t^2)*z.s) ?_,s⟩
    rw [map_mul,map_mul,k,second_rate_invariant _ (Or.inr rfl),second_quadratic_sign,mul_neg]
  exact ⟨mu.ne,(pow_le_one₀ zero_le mu.le).trans_lt h.pole⟩

#print axioms secondEightMiddle
#print axioms secondEightFirst
#print axioms second_quadratic_sign
#print axioms second_eight_sign

end
end MultiplicationBudget.BReflection.Semilinear


namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare IsDedekindDomain
open MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 22000
set_option synthInstance.maxHeartbeats 180000

local instance octicPeakEightScales1 : Algebra PencilField PencilSource := pencilAlgebra familyTwo familyTwo_injective
local instance octicPeakEightScales2 : Algebra PencilBase PencilSource := pencilBaseAlgebra familyTwo familyTwo_injective
local instance octicPeakEightScales3 : IsScalarTower PencilBase PencilField PencilSource := pencilTower familyTwo familyTwo_injective
local instance octicPeakEightScales4 : Module.Finite PencilField PencilSource := actualPencilFinite familyTwo familyTwo_injective
local instance octicPeakEightScales5 : Algebra.IsSeparable PencilField PencilSource := inferInstance
local instance octicPeakEightScales6 : Module.IsTorsionFree PencilBase PencilSource :=
  .trans_faithfulSMul PencilBase PencilField PencilSource
local notation "C₂" => SecondOriginalIntegral
local instance octicPeakEightScales7 : IsDedekindDomain C₂ :=
  IsIntegralClosure.isDedekindDomain PencilBase PencilField PencilSource C₂
local instance octicPeakEightScales8 : IsFractionRing C₂ PencilSource :=
  integralClosure.isFractionRing_of_finite_extension PencilField PencilSource


open MultiplicationBudget.PencilTwist
open MultiplicationBudget.PencilTwist.Terminal SecondPole
local instance octicPeakEightScales9 (R : Type) [CommRing R] [Algebra ℚ R] : Algebra ℚ (DualNumber R) := secondDualRatAlgebra R


def secondOcticFirst (μ σ : PencilSource) :=
  let w := secondOriginalEvenRow
  firstEntries trueParam μ σ actualSecondShiftedA w.f w.s (Q secondTrueY false)

def secondOcticOther (μ σ A : PencilSource) :=
  let u := secondOriginalOddRow
  wideOther trueParam μ σ secondFiniteShiftedB u.g u.r secondN
    (secondOriginalEvenRow.x*secondFiniteActualH.snd) (-secondTrueY 29/8) (Q secondTrueY true) A

/-- No extension of the physical field is needed to select the directions.
The second multiplier may grow in the deep constant region. -/
structure OcticScale (q : SecondActualPrime) (μ σ : PencilSource) : Prop where
  peak : secondEightPeak q
  nonzero : μ≠0
  fixed : fractionSign P31 μ=μ
  fixed' : fractionSign P31 σ=σ
  speed : secondV q μ * secondV q secondOriginalEvenRow.d≤1
  lower : secondV q (σ*secondOriginalEvenRow.s)^2<secondV q secondOriginalEvenRow.d^3

variable {q : SecondActualPrime} {μ σ : PencilSource}

theorem OcticScale.less (h : OcticScale q μ σ) : secondV q μ<1 := by
  exact (lt_mul_of_one_lt_right (pos_of_ne_zero ((_root_.map_ne_zero (secondV q)).mpr h.nonzero))
    h.peak.1).trans_le h.speed

theorem OcticScale.reduce (h : OcticScale q μ σ) (x : PencilSource)
    (e : secondV q x^2<secondV q secondOriginalEvenRow.d^3) :
    secondV q (μ*x)^2<secondV q secondOriginalEvenRow.d := by
  let v := secondV q
  let d := secondOriginalEvenRow.d
  have m : 0<v μ := pos_of_ne_zero ((_root_.map_ne_zero v).mpr h.nonzero)
  rw [map_mul,mul_pow]
  refine (mul_lt_mul_of_pos_left e (pow_pos m 2)).trans_le ?_
  rw [pow_succ (v d) 2,←mul_assoc,←mul_pow]
  exact mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le h.speed)

theorem OcticScale.direction (h : OcticScale q μ σ) (hq : secondGood q) :
    let v := secondV q
    ∀ j, v (secondOcticFirst μ σ j)≠1 ∧ v (secondOcticFirst μ σ j)^2<v secondOriginalEvenRow.d := by
  let v := secondV q
  let z := secondOriginalEvenRow
  change ∀ j, v (secondOcticFirst μ σ j)≠1 ∧ v (secondOcticFirst μ σ j)^2<v z.d
  have odd {x : PencilSource} (e : fractionSign P31 x= -x) : v x≠1 :=
    fun qx=>(second_integral_odd_small q hq _ e qx.le).ne qx
  intro j
  fin_cases j
  · have e := second_shifted_a_control q
    refine ⟨fun u=>(actualSecondShiftedA_small q hq (e.2 u.le)).ne u,
      (pow_le_pow_left₀ zero_le e.1 2).trans_lt ?_⟩
    rcases max_choice (v z.a) (v trueParam) with a|a
    · rw [a]
      exact h.peak.2.1
    rw [a]
    exact (pow_le_one₀ zero_le (secondAdic_trueParam_small q).le).trans_lt h.peak.1
  · refine ⟨odd (x:=μ*z.f) ?_,h.reduce _ h.peak.2.2⟩
    rw [map_mul,h.fixed,second_rate_sign.2.2,mul_neg]
  · refine ⟨odd (x:=μ*σ*z.s) ?_,?_⟩
    · rw [map_mul,map_mul,h.fixed,h.fixed',second_quadratic_sign,mul_neg]
    change v (μ*σ*z.s)^2<v z.d
    rw [mul_assoc]
    exact h.reduce _ h.lower
  have m : v (μ*trueParam*Q secondTrueY false)<1 := by
    rw [map_mul,(second_intermediate_units q).2.1,mul_one,map_mul]
    exact (mul_le_of_le_one_right zero_le (secondAdic_trueParam_small q).le).trans_lt h.less
  exact ⟨m.ne,(pow_le_one₀ zero_le m.le).trans_lt h.peak.1⟩

#print axioms secondOcticFirst
#print axioms secondOcticOther
#print axioms OcticScale
#print axioms OcticScale.less
#print axioms OcticScale.reduce
#print axioms OcticScale.direction

end
end MultiplicationBudget.BReflection.Semilinear


namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare IsDedekindDomain
open MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 22000
set_option synthInstance.maxHeartbeats 180000

local instance octicPeakEightFrame1 : Algebra PencilField PencilSource := pencilAlgebra familyTwo familyTwo_injective
local instance octicPeakEightFrame2 : Algebra PencilBase PencilSource := pencilBaseAlgebra familyTwo familyTwo_injective
local instance octicPeakEightFrame3 : IsScalarTower PencilBase PencilField PencilSource := pencilTower familyTwo familyTwo_injective
local instance octicPeakEightFrame4 : Module.Finite PencilField PencilSource := actualPencilFinite familyTwo familyTwo_injective
local instance octicPeakEightFrame5 : Algebra.IsSeparable PencilField PencilSource := inferInstance
local instance octicPeakEightFrame6 : Module.IsTorsionFree PencilBase PencilSource :=
  .trans_faithfulSMul PencilBase PencilField PencilSource
local notation "C₂" => SecondOriginalIntegral
local instance octicPeakEightFrame7 : IsDedekindDomain C₂ :=
  IsIntegralClosure.isDedekindDomain PencilBase PencilField PencilSource C₂
local instance octicPeakEightFrame8 : IsFractionRing C₂ PencilSource :=
  integralClosure.isFractionRing_of_finite_extension PencilField PencilSource


open MultiplicationBudget.PencilTwist
open MultiplicationBudget.PencilTwist.Terminal SecondPole
local instance octicPeakEightFrame9 (R : Type) [CommRing R] [Algebra ℚ R] : Algebra ℚ (DualNumber R) := secondDualRatAlgebra R


structure OcticFrame (q : SecondActualPrime) where
  A : PencilSource
  B : PencilSource
  a : Fin 4→secondDVR q
  b : Fin 7→secondDVR q

variable {q : SecondActualPrime} {μ σ : PencilSource}

structure OcticFrame.Valid (d : OcticFrame q) (μ σ : PencilSource) : Prop where
  scale : OcticScale q μ σ
  na : d.A≠0
  nb : d.B≠0
  odd : secondV q d.A≠1
  first : secondV q d.A^2<secondV q secondOriginalEvenRow.d
  small : secondV q μ*secondV q d.A^2<1
  upper : ∀ j, primeToField (secondIdeal q) (d.a j)=secondOcticFirst μ σ j/d.A
  lower : ∀ j, primeToField (secondIdeal q) (d.b j)=secondOcticOther μ σ d.A j/d.B
  liveA : ∃ j, IsLocalRing.residue (secondDVR q) (d.a j)≠0
  liveB : ∃ j, IsLocalRing.residue (secondDVR q) (d.b j)≠0
  boundA : ∀ j, secondV q (secondOcticFirst μ σ j)≤secondV q d.A
  boundB : ∀ j, secondV q (secondOcticOther μ σ d.A j)≤secondV q d.B
  aQ : secondV q μ*secondV q trueParam≤secondV q d.A
  bP : secondV q μ*secondV q d.A^2≤secondV q d.B
  bQ : secondV q μ≤secondV q d.B
  param : secondV q trueParam≤secondV q d.A*secondV q d.B
  mixed : secondV q (μ*(secondOriginalEvenRow.x*secondFiniteActualH.snd))≤secondV q d.A*secondV q d.B
  label : IsLocalRing.residue (secondDVR q) (d.a 3)≠0 ↔
    secondV q μ*secondV q trueParam=secondV q d.A
  cubic : IsLocalRing.residue (secondDVR q) (d.b 3)≠0 ↔
    secondV q μ*secondV q d.A^2=secondV q d.B
  linear : IsLocalRing.residue (secondDVR q) (d.b 4)≠0 ↔ secondV q μ=secondV q d.B
  separate : IsLocalRing.residue (secondDVR q) (d.b 3)*IsLocalRing.residue (secondDVR q) (d.b 4)=0

theorem OcticScale.select (h : OcticScale q μ σ) (hq : secondGood q) :
    ∃ d : OcticFrame q, d.Valid μ σ := by
  let z := secondOriginalEvenRow
  let u := secondOriginalOddRow
  let v := secondV q
  let i := primeToField (secondIdeal q)
  let ρ := IsLocalRing.residue (secondDVR q)
  have hi := primeToField_injective (secondIdeal q)
  have hv : ∀ x, (∃ a, i a=x) ↔ v x≤1 := second_scalar_local_iff q
  have hz : trueParam≠0 := fun e =>
    X_ne_zero ((IsFractionRing.injective PolySource PencilSource) (e.trans (map_zero _).symm))
  obtain ⟨hn,ha,hb⟩ := second_intermediate_units q
  have nQ := (_root_.map_ne_zero v).mp (ha.trans_ne one_ne_zero)
  obtain ⟨A,a,na,ea,la,ba,⟨j,ej⟩⟩ :=
    select_column v i hi hv (secondOcticFirst μ σ)
      ⟨3,mul_ne_zero (mul_ne_zero h.nonzero hz) nQ⟩
  have nz : v A≠1 ∧ v A^2<v z.d := by rw [ej];exact h.direction hq j
  have sa : v μ*v A^2<1 :=
    (mul_lt_mul_of_pos_left nz.2 (pos_of_ne_zero ((_root_.map_ne_zero v).mpr h.nonzero))).trans_le h.speed
  have ma : v (μ*trueParam*Q secondTrueY false)≤v A := ba 3
  rw [map_mul,map_mul,ha,mul_one] at ma
  have aq : ρ (a 3)≠0 ↔ v μ*v trueParam=v A := by
    have e : i (a 3)=μ*trueParam*Q secondTrueY false/A := ea 3
    rw [residue_unit v i hi hv,e,map_div₀,div_eq_one_iff_eq ((_root_.map_ne_zero v).mpr na),
      map_mul,map_mul,ha,mul_one]
  obtain ⟨B,b,nb,eb,lb,_,_,_,ca,cb,ab,η,bp,bq,pq⟩ :=
    rate_other v i hi hv trueParam μ σ secondFiniteShiftedB u.g u.r secondN
      (z.x*secondFiniteActualH.snd) (-secondTrueY 29/8) (Q secondTrueY true) A
      h.nonzero na nz.1 hn (second_exchanged_unit q) hb
  have bb : ∀ k, v (secondOcticOther μ σ A k)≤v B := by
    intro k
    have w : v (secondOcticOther μ σ A k/B)≤1 := (hv _).mp ⟨b k,eb k⟩
    rwa [map_div₀,div_le_one₀ (pos_of_ne_zero ((_root_.map_ne_zero v).mpr nb))] at w
  exact ⟨⟨A,B,a,b⟩,h,na,nb,nz.1,nz.2,sa,ea,eb,la,lb,ba,bb,ma,ca,cb,ab,η,aq,bp,bq,pq⟩

theorem OcticFrame.Valid.disjoint {d : OcticFrame q} (h : d.Valid μ σ)
    (live : IsLocalRing.residue (secondDVR q) (d.a 3)≠0) :
    IsLocalRing.residue (secondDVR q) (d.b 3)=0 ∧
      IsLocalRing.residue (secondDVR q) (d.b 4)=0 := by
  have hz : trueParam≠0 := fun e =>
    X_ne_zero ((IsFractionRing.injective PolySource PencilSource) (e.trans (map_zero _).symm))
  obtain ⟨l,r⟩ := eight_extra_exclusive (pos_of_ne_zero ((_root_.map_ne_zero (secondV q)).mpr hz))
    h.scale.less h.param (h.label.mp live) h.small
  exact ⟨Classical.byContradiction (fun e=>r.ne (h.cubic.mp e)),Classical.byContradiction (fun e=>l.ne (h.linear.mp e))⟩

#print axioms OcticFrame
#print axioms OcticFrame.Valid
#print axioms OcticScale.select
#print axioms OcticFrame.Valid.disjoint

end
end MultiplicationBudget.BReflection.Semilinear


namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare IsDedekindDomain
open MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 22000
set_option synthInstance.maxHeartbeats 180000

local instance octicPeakEightBands1 : Algebra PencilField PencilSource := pencilAlgebra familyTwo familyTwo_injective
local instance octicPeakEightBands2 : Algebra PencilBase PencilSource := pencilBaseAlgebra familyTwo familyTwo_injective
local instance octicPeakEightBands3 : IsScalarTower PencilBase PencilField PencilSource := pencilTower familyTwo familyTwo_injective
local instance octicPeakEightBands4 : Module.Finite PencilField PencilSource := actualPencilFinite familyTwo familyTwo_injective
local instance octicPeakEightBands5 : Algebra.IsSeparable PencilField PencilSource := inferInstance
local instance octicPeakEightBands6 : Module.IsTorsionFree PencilBase PencilSource :=
  .trans_faithfulSMul PencilBase PencilField PencilSource
local notation "C₂" => SecondOriginalIntegral
local instance octicPeakEightBands7 : IsDedekindDomain C₂ :=
  IsIntegralClosure.isDedekindDomain PencilBase PencilField PencilSource C₂
local instance octicPeakEightBands8 : IsFractionRing C₂ PencilSource :=
  integralClosure.isFractionRing_of_finite_extension PencilField PencilSource


open MultiplicationBudget.PencilTwist
open MultiplicationBudget.PencilTwist.Terminal SecondPole
local instance octicPeakEightBands9 (R : Type) [CommRing R] [Algebra ℚ R] : Algebra ℚ (DualNumber R) := secondDualRatAlgebra R


variable {q : SecondActualPrime} {μ : PencilSource}

local notation "Z" => secondOriginalEvenRow

theorem second_octic_invariant :
    fractionSign P31 (Z).d=(Z).d :=
  (good_twelfth (secondDualGrade (fractionSign P31)) actual_secondDual_aligned 8).2

theorem OcticScale.pole (p : secondEightPeak q) :
    (Z).d≠0 ∧ fractionSign P31 (Z).d⁻¹=(Z).d⁻¹ ∧ secondV q (Z).d⁻¹*secondV q (Z).d=1 := by
  have dp : 0<secondV q (Z).d := zero_lt_one.trans p.1
  refine ⟨(secondV q).pos_iff.mp dp,?_,?_⟩
  · rw [map_inv₀,second_octic_invariant]
  rw [map_inv₀,inv_mul_cancel₀ dp.ne']

theorem OcticScale.finite (p : secondEightPeak q) (s : secondV q (Z).s^2<secondV q (Z).d^5) :
    OcticScale q (Z).d⁻¹ (Z).d⁻¹ := by
  obtain ⟨n,h,k⟩ := OcticScale.pole p
  refine ⟨p,inv_ne_zero n,h,h,k.le,?_⟩
  rw [map_mul,mul_pow,map_inv₀,inv_pow,inv_mul_lt_iff₀ (pow_pos (zero_lt_one.trans p.1) 2),
    ←pow_add]
  exact s

theorem OcticScale.shallow (p : secondEightPeak q) (t : secondV q (Z).d^2<secondV q (Z).t)
    (s : secondV q (Z).s^2<secondV q (Z).d*secondV q (Z).t^2) :
    OcticScale q (Z).d⁻¹ ((Z).d/(Z).t) := by
  let v := secondV q
  obtain ⟨n,h,k⟩ := OcticScale.pole p
  have dp : 0<v (Z).d := zero_lt_one.trans p.1
  have tp := (pow_pos dp 2).trans t
  refine ⟨p,inv_ne_zero n,h,?_,k.le,?_⟩
  · rw [map_div₀,second_octic_invariant,second_rate_sign.1]
  rw [map_mul,mul_pow,map_div₀,div_pow,div_mul_eq_mul_div,div_lt_iff₀ (pow_pos tp 2),
    pow_succ (v (Z).d) 2,mul_assoc]
  exact mul_lt_mul_of_pos_left s (pow_pos dp 2)

theorem OcticScale.deep (p : secondEightPeak q) (t : secondV q (Z).d^2<secondV q (Z).t)
    (s : secondV q (Z).c^2*secondV q (Z).s^2<secondV q (Z).d^3*secondV q (Z).t^4) :
    OcticScale q (Z).d⁻¹ ((Z).c/(Z).t^2) := by
  obtain ⟨n,h,k⟩ := OcticScale.pole p
  have tp := (pow_pos (zero_lt_one.trans p.1) 2).trans t
  refine ⟨p,inv_ne_zero n,h,second_rate_invariant _ (Or.inr rfl),k.le,?_⟩
  rw [map_mul,mul_pow,map_div₀,map_pow,div_pow,div_mul_eq_mul_div,←pow_mul,
    div_lt_iff₀ (pow_pos tp _)]
  exact s

theorem OcticScale.middle (p : secondEightMiddle q) (m : μ=(Z).t/(Z).c ∨ μ=(Z).c/(Z).t^2) :
    OcticScale q μ ((Z).c/(Z).t^2) := by
  let v := secondV q
  change EightMiddle v (Z).a (Z).d (Z).f (Z).t (Z).c (Z).s at p
  obtain ⟨ht,hc⟩ := p.large
  have t := v.pos_iff.mp (zero_lt_one.trans ht)
  have c := v.pos_iff.mp (zero_lt_one.trans (ht.trans hc))
  have n : μ≠0 := by
    rcases m with rfl|rfl
    · exact div_ne_zero t c
    exact div_ne_zero c (pow_ne_zero _ t)
  refine ⟨⟨p.pole,p.first,p.sixth⟩,n,second_rate_invariant _ m,
    second_rate_invariant _ (Or.inr rfl),(p.major m).2.1.le,?_⟩
  rw [map_mul,mul_pow,map_div₀,map_pow,div_pow,div_mul_eq_mul_div,←pow_mul,
    div_lt_iff₀ (pow_pos (zero_lt_one.trans ht) _)]
  exact p.pair

#print axioms second_octic_invariant
#print axioms OcticScale.pole
#print axioms OcticScale.finite
#print axioms OcticScale.shallow
#print axioms OcticScale.deep
#print axioms OcticScale.middle

end
end MultiplicationBudget.BReflection.Semilinear
