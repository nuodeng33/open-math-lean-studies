import SecondPoleLinkSharp
import SecondPoleLinkMiddleRange
import SecondPoleLinkLostTop

/-! From a prime in the actual intermediate range to a normalized chart.
The top quadratic, normalized directions, possible enlarged mixed scale,
and the two possible exchanged scales are obtained before any low-row
specialization. -/
namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare IsDedekindDomain
open MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000
set_option synthInstance.maxHeartbeats 180000

local instance : Algebra PencilField PencilSource := pencilAlgebra familyTwo familyTwo_injective
local instance : Algebra PencilBase PencilSource := pencilBaseAlgebra familyTwo familyTwo_injective
local instance : IsScalarTower PencilBase PencilField PencilSource := pencilTower familyTwo familyTwo_injective
local instance : Module.Finite PencilField PencilSource := actualPencilFinite familyTwo familyTwo_injective
local instance : Algebra.IsSeparable PencilField PencilSource := inferInstance
local instance : Module.IsTorsionFree PencilBase PencilSource :=
  .trans_faithfulSMul PencilBase PencilField PencilSource
local notation "C₂" => SecondOriginalIntegral
local instance : IsDedekindDomain C₂ :=
  IsIntegralClosure.isDedekindDomain PencilBase PencilField PencilSource C₂
local instance : IsFractionRing C₂ PencilSource :=
  integralClosure.isFractionRing_of_finite_extension PencilField PencilSource


open MultiplicationBudget.PencilTwist
open MultiplicationBudget.PencilTwist.Terminal


theorem second_normal_top :
    secondFiniteActualH.snd=
      120*actualSecondShiftedA*secondFiniteShiftedB+trueParam*secondN := by
  have h := second_scalar_recenter
  have h27 : secondOriginalTargetLabels 27=secondTrueY 27*trueParam := by
    unfold secondTrueY
    rw [secondOriginalTargetLabels,scale,show dst₂ (27:Fin 31)%2=1 by decide,pow_one]
  have h30 : secondOriginalTargetLabels 30=secondTrueY 30*trueParam := by
    unfold secondTrueY
    rw [secondOriginalTargetLabels,scale,show dst₂ (30:Fin 31)%2=1 by decide,pow_one]
  have h29 : secondOriginalTargetLabels 29=secondTrueY 29 := by
    unfold secondTrueY
    rw [secondOriginalTargetLabels,scale,show dst₂ (29:Fin 31)%2=0 by decide,pow_zero,mul_one]
  rw [h27,h30,h29] at h
  unfold secondN
  linear_combination h/8

def secondMidFirst (μ : PencilSource) : Fin 4 → PencilSource :=
  let z := secondOriginalEvenRow
  SecondPole.firstEntries trueParam μ (z.c/z.t^2) actualSecondShiftedA z.f z.s (Q secondTrueY false)

def secondMidOther (μ A : PencilSource) : Fin 6 → PencilSource :=
  let z := secondOriginalEvenRow
  let u := secondOriginalOddRow
  SecondPole.secondEntries trueParam μ (z.c/z.t^2) secondFiniteShiftedB u.g u.r
    secondN (Q secondTrueY true) (z.x*secondFiniteActualH.snd) A

/-- The two lists carry the actual scalars (a,f,s,Q) and (b,g,r,R,n,η).
The scalar denoted by J is the rescaled degree-thirteen slope h₁. -/
structure SecondMiddle (q : SecondActualPrime) where
  μ : PencilSource
  A : PencilSource
  B : PencilSource
  P : secondDVR q
  S : secondDVR q
  w : Fin 4 → secondDVR q
  y : Fin 6 → secondDVR q
  J : secondDVR q

def SecondMiddle.Normalized (q : SecondActualPrime) (d : SecondMiddle q) : Prop :=
  let V := secondV q
  let i := primeToField (secondIdeal q)
  let ρ := IsLocalRing.residue (secondDVR q)
  let z := secondOriginalEvenRow
  let σ := z.c/z.t^2
  let a := ρ (d.w 0)
  let f := ρ (d.w 1)
  let s := ρ (d.w 2)
  let Q₁ := ρ (d.w 3)
  let b := ρ (d.y 0)
  let g := ρ (d.y 1)
  let r := ρ (d.y 2)
  let Q₂ := ρ (d.y 3)
  let n := ρ (d.y 4)
  let η := ρ (d.y 5)
  let H := 120*a*b+n
  d.μ ≠ 0 ∧ V d.μ<1 ∧ d.A≠0 ∧ d.B≠0 ∧
  i d.P=(z.t/z.c)/d.μ ∧ i d.S=σ/d.μ ∧
  (∀ j, i (d.w j)=secondMidFirst d.μ j/d.A) ∧
  (∀ j, i (d.y j)=secondMidOther d.μ d.A j/d.B) ∧
  i d.J=d.μ*secondFiniteActualH1.snd/(d.A*d.B) ∧
  V trueParam≤V d.A*V d.B ∧ V d.μ*V trueParam≤V d.A ∧ V d.μ≤V d.B ∧
  (V z.f≤1 → V (σ*z.s)≤1 → V d.A<1) ∧
  (ρ d.S=1 ∨ (ρ d.S=0 ∧ ρ d.P=1)) ∧
  (ρ d.S=1 → d.μ=σ) ∧
  (ρ d.S=1 → ρ d.P= -4/3 →
    (V z.t)^3=(V z.c)^2 ∧ V (3*z.t^3+4*z.c^2)<(V z.c)^2) ∧
  ¬ (a=0 ∧ f=0 ∧ s=0 ∧ Q₁=0) ∧
  ¬ (b=0 ∧ g=0 ∧ r=0 ∧ Q₂=0 ∧ n=0 ∧ η=0) ∧
  Q₁*Q₂=0 ∧
  (n≠0 →
    (Q₁≠0 → V d.A=V d.μ*V trueParam ∧ V d.B=(V d.μ)⁻¹) ∧
    (Q₂≠0 → V d.A=V (trueParam/d.μ) ∧ V d.B=V d.μ)) ∧
  ((1<V (d.μ*z.x) ∧ H=0 ∧ η=6*ρ d.J) ∨
    ∃ X : secondDVR q, i X=d.μ*z.x ∧ η=ρ X*H ∧
      -H*(ρ X)^2/6+ρ d.J*ρ X+2*f*g/3=0)

theorem second_middle_exists (q : SecondActualPrime) (hq : secondGood q)
    (ha : secondV q secondOriginalEvenRow.a ≤ 1)
    (hd : secondV q secondOriginalEvenRow.d ≤ 1)
    (ht : 1 < secondV q secondOriginalEvenRow.t)
    (hlo : secondV q secondOriginalEvenRow.t < secondV q secondOriginalEvenRow.c)
    (hhi : secondV q secondOriginalEvenRow.c < (secondV q secondOriginalEvenRow.t)^2) :
    ∃ d : SecondMiddle q, d.Normalized q := by
  let V := secondV q
  let z := secondOriginalEvenRow
  let u := secondOriginalOddRow
  let σ := z.c/z.t^2
  let i := primeToField (secondIdeal q)
  let ρ := IsLocalRing.residue (secondDVR q)
  have hi := primeToField_injective (secondIdeal q)
  have hv : ∀ x, (∃ a, i a=x) ↔ V x≤1 := second_scalar_local_iff q
  have hz : trueParam ≠ 0 := fun h =>
    X_ne_zero ((IsFractionRing.injective PolySource PencilSource) (h.trans (map_zero _).symm))
  obtain ⟨μ,P,S,hm,hs,hP,hS,hc,hσ,hlimit⟩ :=
    SecondPole.middle_scales V i hi hv z.t z.c ht hlo hhi
  obtain ⟨h₀,h₁,h₂⟩ := second_intermediate_units q
  obtain ⟨A,B,w,y,hA,hB,hw,hy,hAB,hμz,hμB,hsmall,hdirA,hdirB,hpair,htable⟩ :=
    SecondPole.middle_choose V i hi hv trueParam μ σ actualSecondShiftedA secondFiniteShiftedB
      z.f u.g z.s u.r (z.x*secondFiniteActualH.snd) secondN (Q secondTrueY false) (Q secondTrueY true)
      hz hm hs h₀ h₁ h₂
  have ha' : i (w 0)=actualSecondShiftedA/A := hw 0
  have hb' : i (y 0)=secondFiniteShiftedB/B := hy 0
  have hα : V actualSecondShiftedA ≤ V A := by
    have h := (hv _).mp ⟨w 0,rfl⟩
    rwa [ha',map_div₀,div_le_one₀ (pos_iff_ne_zero.mpr ((_root_.map_ne_zero V).mpr hA))] at h
  have hβ : V secondFiniteShiftedB ≤ V B := by
    have h := (hv _).mp ⟨y 0,rfl⟩
    rwa [hb',map_div₀,div_le_one₀ (pos_iff_ne_zero.mpr ((_root_.map_ne_zero V).mpr hB))] at h
  obtain ⟨hmid,hzero⟩ := second_intermediate_high q ha hd μ A B hs hA hB hAB hμz hμB hα hβ
  let H := 120*w 0*y 0+y 4
  have hn : i (y 4)=trueParam*secondN/A/B := hy 4
  have hH : i H=secondFiniteActualH.snd/(A*B) := by
    unfold H
    rw [map_add,map_mul,map_mul,map_ofNat,ha',hb',hn,second_normal_top]
    field_simp
  have hη : i (y 5)=μ*z.x*secondFiniteActualH.snd/(A*B) := by
    rw [hy]
    change μ*(z.x*secondFiniteActualH.snd)/A/B=_
    field_simp
  obtain ⟨J,hJ,hx⟩ := SecondPole.scaled_top V i hi hv z.x z.f u.g secondFiniteActualH.snd
    secondFiniteActualH0.snd secondFiniteActualH1.snd A B μ hA hB secondFiniteActual_high_zero
    hmid hzero (w 1) (y 1) H (y 5) (hw 1) (hy 1) hH hη
  have hred : ρ H=120*ρ (w 0)*ρ (y 0)+ρ (y 4) := by
    unfold H
    rw [map_add,map_mul,map_mul,map_ofNat]
  rw [hred] at hx
  refine ⟨⟨μ,A,B,P,S,w,y,J⟩,hm,hs,hA,hB,hP,hS,hw,hy,hJ,hAB,hμz,hμB,?_,
    hc,hσ,hlimit,hdirA,hdirB,hpair,htable,hx⟩
  exact fun hf hσs => hsmall (actualSecondShiftedA_small q hq ha) hf
    (secondAdic_trueParam_small q) hσs

#print axioms second_normal_top
#print axioms secondMidFirst
#print axioms secondMidOther
#print axioms SecondMiddle
#print axioms SecondMiddle.Normalized
#print axioms second_middle_exists

end
end MultiplicationBudget.BReflection.Semilinear

