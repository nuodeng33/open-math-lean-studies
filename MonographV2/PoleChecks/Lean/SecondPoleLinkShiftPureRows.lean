import SecondPoleLinkShiftFourth
import SecondPoleLinkShiftSlope
import SecondPoleLinkDeepCut

namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare IsDedekindDomain
open MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 22000
set_option synthInstance.maxHeartbeats 180000

local instance insideShiftTopRows1 : Algebra PencilField PencilSource := pencilAlgebra familyTwo familyTwo_injective
local instance insideShiftTopRows2 : Algebra PencilBase PencilSource := pencilBaseAlgebra familyTwo familyTwo_injective
local instance insideShiftTopRows3 : IsScalarTower PencilBase PencilField PencilSource := pencilTower familyTwo familyTwo_injective
local instance insideShiftTopRows4 : Module.Finite PencilField PencilSource := actualPencilFinite familyTwo familyTwo_injective
local instance insideShiftTopRows5 : Algebra.IsSeparable PencilField PencilSource := inferInstance
local instance insideShiftTopRows6 : Module.IsTorsionFree PencilBase PencilSource :=
  .trans_faithfulSMul PencilBase PencilField PencilSource
local notation "C₂" => SecondOriginalIntegral
local instance insideShiftTopRows7 : IsDedekindDomain C₂ :=
  IsIntegralClosure.isDedekindDomain PencilBase PencilField PencilSource C₂
local instance insideShiftTopRows8 : IsFractionRing C₂ PencilSource :=
  integralClosure.isFractionRing_of_finite_extension PencilField PencilSource


open MultiplicationBudget.PencilTwist
open MultiplicationBudget.PencilTwist.Terminal SecondPole
local instance insideShiftTopRows9 (R : Type) [CommRing R] [Algebra ℚ R] : Algebra ℚ (DualNumber R) := secondDualRatAlgebra R


theorem second_disp_heads :
    let V := dispBaseV
    let W := dispBaseW
    let Y := secondOriginalTargetLabels
    let a := actualSecondShiftedA
    let B := ratio29
    (V.coeff 6).fst=Y 30/4-2*a ∧ (V.coeff 5).snd=8*B-2*(shiftb+B) ∧
    (W.coeff 2).fst=3*a+Y 30/8 ∧ (W.coeff 1).snd=3*(shiftb+B) := by
  let Y := secondOriginalDualTarget
  let z := secondOriginalDualRow
  let V := dispBaseV
  let W := dispBaseW
  have hy : Centered Y 32 := by
    change Centered secondOriginalDualTarget 32
    rw [←secondOriginalDual_target_eq]
    exact AffineB.F_top _
  obtain ⟨a,b,u,v,_⟩ := actual_second_H_constant hy z
  change V.coeff 6=Y.coeff 30-2*z.a at a
  change V.coeff 5=Y.coeff 29-2*z.b at b
  change W.coeff 2=3*z.a-Y.coeff 30 at u
  change W.coeff 1=3*z.b-Y.coeff 29 at v
  have h29 : Y.coeff 29=(⟨0,secondOriginalTargetLabels 29⟩:DualNumber PencilSource) :=
    second_dual_ground 29
  have h30 : Y.coeff 30=(⟨secondOriginalTargetLabels 30,0⟩:DualNumber PencilSource) :=
    second_dual_ground 30
  rw [h30] at a u
  rw [h29] at b v
  dsimp only
  rw [a,b,u,v,shiftb_physical,ratio29,actualSecondShiftedA,secondFiniteShiftedB,
    show algebraMap ℚ PencilSource (3/8)=3/8 by norm_num]
  let l := secondOriginalTargetLabels
  change l 30-2*z.a.fst=l 30/4-2*(z.a.fst-3/8*l 30) ∧
    l 29-(2*z.b.snd+0*z.b.fst)=8*(l 29/24)-2*(z.b.snd-3/8*l 29+l 29/24) ∧
    3*z.a.fst-l 30=3*(z.a.fst-3/8*l 30)+l 30/8 ∧
    3*z.b.snd+0*z.b.fst-l 29=3*(z.b.snd-3/8*l 29+l 29/24)
  exact ⟨by ring,by ring,by ring,by ring⟩

theorem SecondShiftBand.head_entries {q : SecondActualPrime} (w : SecondShiftBand q) :
    let x := secondDispArgs q
    let A := secondDispScale
    let B := ratio29
    let s := secondOriginalEvenRow.s
    let V := dispBaseV
    let W := dispBaseW
    DispRed q (secondOriginalTargetLabels 30/A) (x 8*x 10) ∧
    DispRed q ((V.coeff 6).fst/A) (x 8*x 10/4-2*x 0) ∧
    DispRed q ((V.coeff 5).snd/B) 8 ∧
    DispRed q ((W.coeff 2).fst/A) (3*x 0+x 8*x 10/8) ∧
    DispRed q (s^2*(W.coeff 1).snd/B) (3*x 1) := by
  let A := secondDispScale
  let B := ratio29
  let s := secondOriginalEvenRow.s
  let y := secondOriginalTargetLabels
  let x := secondDispArgs q
  have h30 : DispRed q (y 30/A) (x 8*x 10) := by
    have ht : DispRed q (secondTrueY 30) (x 10) :=
      ⟨(secondAdic_trueLabels_unit q 30).le,second_residue_ground q 30⟩
    have hp := w.read_norm.2.2.2.2.2.2.2.1
    refine (hp.mul ht).via ?_ rfl
    change secondTrueY 30*trueParam^(dst₂ (30:Fin 31)%2)/A=trueParam/A*secondTrueY 30
    rw [show dst₂ (30:Fin 31)%2=1 by decide,pow_one]
    ring
  have h2 : DispRed q 2 2 := DispRed.num q 2
  have h3 : DispRed q 3 3 := DispRed.num q 3
  have h4 : DispRed q 4 4 := DispRed.num q 4
  have h8 : DispRed q 8 8 := DispRed.num q 8
  have hb := w.bounds.hb0
  have hβ := w.read_norm.1
  have hsmall : DispRed q (shiftb/B+1) 0 := DispRed.small
    (second_shift_scales q w.good w.a w.d w.f w.s).2.2.2.1
  obtain ⟨a,b,c,d⟩ := second_disp_heads
  dsimp only
  refine ⟨h30,?_,?_,?_,?_⟩
  · refine ((h30.div h4 (by norm_num)).sub (h2.mul w.alpha)).via ?_ rfl
    rw [a]
    unfold A y
    ring
  · refine (h8.sub (h2.mul hsmall)).via ?_ (by ring)
    rw [b]
    unfold B
    field_simp
    ring
  · refine ((h3.mul w.alpha).add (h30.div h8 (by norm_num))).via ?_ rfl
    rw [c]
    unfold A y
    ring
  refine (h3.mul hβ).via ?_ rfl
  rw [d]
  field_simp
  ring

#print axioms second_disp_heads
#print axioms SecondShiftBand.head_entries

end
end MultiplicationBudget.BReflection.Semilinear

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open Polynomial MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB MultiplicationBudget.StagesB
open MF25.ReflectionSixthPacket.RatJet MultiplicationBudget.BReflection.TransferBase64
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 28000

variable {K : Type} [Field K]

theorem disp_top_scalar (M : ℕ→DualNumber K) (s r c e w₂ w₁ v₆ t₈ t₉ p₈ p₇ : DualNumber K)
    (hs : s.snd=0) (hr : r.fst=0) (he : e.fst=0)
    (h : M 11+s*e*w₂+2*s*r=0 ∧
      M 10+2*c*s-w₂*s^2-s*(p₈-t₉*e)+r*w₂*e=0 ∧
      M 9+2*c*r-w₁*s^2+2*v₆*s*r-s*(p₇-e*t₈)-r*p₈+r*e*t₉=0) :
    (M 11).snd+s.fst*e.snd*w₂.fst+2*s.fst*r.snd=0 ∧
    (M 10).fst+2*c.fst*s.fst-w₂.fst*s.fst^2-s.fst*p₈.fst=0 ∧
    (M 9).snd+2*c.fst*r.snd-w₁.snd*s.fst^2+2*v₆.fst*s.fst*r.snd-
      s.fst*(p₇.snd-e.snd*t₈.fst)-r.snd*p₈.fst=0 := by
  have h1 := congrArg TrivSqZeroExt.snd h.1
  have h2 := congrArg TrivSqZeroExt.fst h.2.1
  have h3 := congrArg TrivSqZeroExt.snd h.2.2
  simp only [TrivSqZeroExt.fst_add,TrivSqZeroExt.fst_mul,TrivSqZeroExt.fst_sub,TrivSqZeroExt.fst_zero,
    TrivSqZeroExt.snd_add,TrivSqZeroExt.snd_sub,TrivSqZeroExt.snd_zero,
    show ∀ a b : DualNumber K, (a*b).snd=a.fst*b.snd+a.snd*b.fst from fun _ _ => rfl,
    show (2:DualNumber K).snd=0 from rfl,show (2:DualNumber K).fst=(2:K) from rfl,
    pow_two,hs,hr,he,mul_zero,zero_mul,zero_add,add_zero,sub_zero] at h1 h2 h3
  rw [pow_two]
  exact ⟨h1,h2,h3⟩

#print axioms disp_top_scalar
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole

namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare IsDedekindDomain
open MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 22000
set_option synthInstance.maxHeartbeats 180000

local instance insideShiftTopRows10 : Algebra PencilField PencilSource := pencilAlgebra familyTwo familyTwo_injective
local instance insideShiftTopRows11 : Algebra PencilBase PencilSource := pencilBaseAlgebra familyTwo familyTwo_injective
local instance insideShiftTopRows12 : IsScalarTower PencilBase PencilField PencilSource := pencilTower familyTwo familyTwo_injective
local instance insideShiftTopRows13 : Module.Finite PencilField PencilSource := actualPencilFinite familyTwo familyTwo_injective
local instance insideShiftTopRows14 : Algebra.IsSeparable PencilField PencilSource := inferInstance
local instance insideShiftTopRows15 : Module.IsTorsionFree PencilBase PencilSource :=
  .trans_faithfulSMul PencilBase PencilField PencilSource
local notation "C₂" => SecondOriginalIntegral
local instance insideShiftTopRows16 : IsDedekindDomain C₂ :=
  IsIntegralClosure.isDedekindDomain PencilBase PencilField PencilSource C₂
local instance insideShiftTopRows17 : IsFractionRing C₂ PencilSource :=
  integralClosure.isFractionRing_of_finite_extension PencilField PencilSource


open MultiplicationBudget.PencilTwist
open MultiplicationBudget.PencilTwist.Terminal SecondPole
local instance insideShiftTopRows18 (R : Type) [CommRing R] [Algebra ℚ R] : Algebra ℚ (DualNumber R) := secondDualRatAlgebra R

variable {q : SecondActualPrime} (w : SecondShiftBand q)
include w in
theorem SecondShiftBand.top_data :
    let z := secondOriginalEvenRow
    let u := secondOriginalOddRow
    let M := secondDispLow.coeff
    let P := dispBaseP
    let e := (P.coeff 11).snd
    let W := dispBaseW
    (M 11).snd+z.s*e*(W.coeff 2).fst+2*z.s*u.r=0 ∧
    (M 10).fst+2*z.c*z.s-(W.coeff 2).fst*z.s^2-z.s*(P.coeff 8).fst=0 ∧
    (M 9).snd+2*z.c*u.r-(W.coeff 1).snd*z.s^2+2*(dispBaseV.coeff 6).fst*z.s*u.r-
      z.s*((P.coeff 7).snd-e*(dispBaseT.coeff 8).fst)-u.r*(P.coeff 8).fst=0 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,hs,hr⟩ := second_original_colors
  let z := secondOriginalDualRow
  let T := dispBaseT
  let P := dispBaseP
  let V := dispBaseV
  let W := dispBaseW
  exact disp_top_scalar secondDispLow.coeff z.s z.r z.c (P.coeff 11) (W.coeff 2) (W.coeff 1)
    (V.coeff 6) (T.coeff 8) (T.coeff 9) (P.coeff 8) (P.coeff 7) hs hr
    (w.grade.2.2.1 11).1 second_disp_top

#print axioms SecondShiftBand.top_data

end
end MultiplicationBudget.BReflection.Semilinear

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open Polynomial MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB MultiplicationBudget.StagesB
open MF25.ReflectionSixthPacket.RatJet MultiplicationBudget.BReflection.TransferBase64
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 28000

variable {K : Type} [Field K]

theorem disp_three_scaled (m11 m10 m9 e s c r w₂ w₁ v₆ t₈ p₈ p₇ A B : K)
    (hA : A=s⁻¹) (hs : s≠0) (hb : B≠0)
    (h : m11+s*e*w₂+2*s*r=0 ∧
      m10+2*c*s-w₂*s^2-s*p₈=0 ∧
      m9+2*c*r-w₁*s^2+2*v₆*s*r-s*(p₇-e*t₈)-r*p₈=0) :
    m11/A/B+(s^2*e/B)*w₂+2*(s^2*r/B)=0 ∧
    m10/A*A^2+2*c-w₂/A-p₈=0 ∧
    m9/B+2*c*((s^2*r/B)*A^2)-s^2*w₁/B+2*v₆*((s^2*r/B)*A)-
      (s^2*p₇/B-(s^2*e/B)*t₈)*A-((s^2*r/B)*A^2)*p₈=0 := by
  subst A
  obtain ⟨a,b,d⟩ := h
  refine ⟨?_,?_,?_⟩
  · linear_combination (norm := (field_simp;ring)) s/B*a
  · linear_combination (norm := (field_simp;ring)) s⁻¹*b
  linear_combination (norm := (field_simp;ring)) 1/B*d

#print axioms disp_three_scaled
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole

namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare IsDedekindDomain
open MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 22000
set_option synthInstance.maxHeartbeats 180000

local instance insideShiftTopRows19 : Algebra PencilField PencilSource := pencilAlgebra familyTwo familyTwo_injective
local instance insideShiftTopRows20 : Algebra PencilBase PencilSource := pencilBaseAlgebra familyTwo familyTwo_injective
local instance insideShiftTopRows21 : IsScalarTower PencilBase PencilField PencilSource := pencilTower familyTwo familyTwo_injective
local instance insideShiftTopRows22 : Module.Finite PencilField PencilSource := actualPencilFinite familyTwo familyTwo_injective
local instance insideShiftTopRows23 : Algebra.IsSeparable PencilField PencilSource := inferInstance
local instance insideShiftTopRows24 : Module.IsTorsionFree PencilBase PencilSource :=
  .trans_faithfulSMul PencilBase PencilField PencilSource
local notation "C₂" => SecondOriginalIntegral
local instance insideShiftTopRows25 : IsDedekindDomain C₂ :=
  IsIntegralClosure.isDedekindDomain PencilBase PencilField PencilSource C₂
local instance insideShiftTopRows26 : IsFractionRing C₂ PencilSource :=
  integralClosure.isFractionRing_of_finite_extension PencilField PencilSource


open MultiplicationBudget.PencilTwist
open MultiplicationBudget.PencilTwist.Terminal SecondPole
local instance insideShiftTopRows27 (R : Type) [CommRing R] [Algebra ℚ R] : Algebra ℚ (DualNumber R) := secondDualRatAlgebra R


open MF25.ReflectionSixthPacket.RatJet

theorem second_disp_P8 : secondDispHigh 8=dispBaseP.coeff 8 := by
  change (pOf secondOriginalDualTarget
    (finiteLowT secondOriginalDualTarget secondDispInput secondDispEta)).coeff 8=_
  rw [second_disp_section.2]
  rfl

theorem SecondShiftBand.rows456 {q : SecondActualPrime} (w : SecondShiftBand q) :
    let x := secondDispArgs q
    let m := fun p=>dispValue x p
    m biProjectedRow3+2*x 9=0 ∧
    2*x 7-3*x 0-(1/8)*(x 8*x 10)-m dispSourceP=0 ∧
    m biProjectedRow5-3*x 1=0 := by
  let v := secondV q
  let z := secondOriginalEvenRow
  let u := secondOriginalOddRow
  let A := secondDispScale
  let B := ratio29
  let M := secondDispLow
  let e := (dispBaseP.coeff 11).snd
  let α := (dispBaseW.coeff 2).fst
  let β := (dispBaseW.coeff 1).snd
  let a := (dispBaseV.coeff 6).fst
  let d := (dispBaseT.coeff 8).fst
  let p := (dispBaseP.coeff 8).fst
  let q₇ := (dispBaseP.coeff 7).snd
  have H := w.bounds
  obtain ⟨h11,h10,h9,_⟩ := w.low_entries
  obtain ⟨_,_,_,hα,hβ⟩ := w.head_entries
  obtain ⟨he,hq,_,_⟩ := w.tight_heads
  obtain ⟨_,_,_,_,_,_,hc,_,hr⟩ := w.read_norm
  have hp := w.high_entries.1
  rw [second_disp_P8] at hp
  have h2 : DispRed q 2 2 := DispRed.num q 2
  have hA : DispRed q A 0 := DispRed.small H.small
  have hd := DispRed.here (show v d≤1 from (w.grade.1 8).2)
  have hα' : DispRed q α 0 := DispRed.small ((w.grade.2.2.2.1 2).2.trans_lt H.small)
  have ha : DispRed q a 0 := DispRed.small ((w.grade.2.1 6).2.trans_lt H.small)
  obtain ⟨h4,h5,h6⟩ := disp_three_scaled (M.coeff 11).snd (M.coeff 10).fst (M.coeff 9).snd
    e z.s z.c u.r α β a d p q₇ A B rfl w.s_ne H.hb0 w.top_data
  have r4 := ((h11.add (he.mul hα')).add (h2.mul hr)).vanish h4
  have r5 := ((((h10.mul (hA.pow 2)).add (h2.mul hc)).sub hα).sub hp).vanish h5
  have r6 := (((((h9.add ((h2.mul hc).mul (hr.mul (hA.pow 2)))).sub hβ).add
    ((h2.mul ha).mul (hr.mul hA))).sub ((hq.sub (he.mul hd)).mul hA)).sub
    ((hr.mul (hA.pow 2)).mul hp)).vanish h6
  dsimp only
  refine ⟨?_,?_,?_⟩
  · simpa only [mul_zero,add_zero] using r4
  · linear_combination r5
  simpa only [zero_pow (by decide : (2:ℕ)≠0),mul_zero,zero_mul,add_zero,sub_zero] using r6

#print axioms second_disp_P8
#print axioms SecondShiftBand.rows456

end
end MultiplicationBudget.BReflection.Semilinear


namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare IsDedekindDomain
open MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 22000
set_option synthInstance.maxHeartbeats 180000

local instance insideShiftPureRows1 : Algebra PencilField PencilSource := pencilAlgebra familyTwo familyTwo_injective
local instance insideShiftPureRows2 : Algebra PencilBase PencilSource := pencilBaseAlgebra familyTwo familyTwo_injective
local instance insideShiftPureRows3 : IsScalarTower PencilBase PencilField PencilSource := pencilTower familyTwo familyTwo_injective
local instance insideShiftPureRows4 : Module.Finite PencilField PencilSource := actualPencilFinite familyTwo familyTwo_injective
local instance insideShiftPureRows5 : Algebra.IsSeparable PencilField PencilSource := inferInstance
local instance insideShiftPureRows6 : Module.IsTorsionFree PencilBase PencilSource :=
  .trans_faithfulSMul PencilBase PencilField PencilSource
local notation "C₂" => SecondOriginalIntegral
local instance insideShiftPureRows7 : IsDedekindDomain C₂ :=
  IsIntegralClosure.isDedekindDomain PencilBase PencilField PencilSource C₂
local instance insideShiftPureRows8 : IsFractionRing C₂ PencilSource :=
  integralClosure.isFractionRing_of_finite_extension PencilField PencilSource


open MultiplicationBudget.PencilTwist
open MultiplicationBudget.PencilTwist.Terminal SecondPole
local instance insideShiftPureRows9 (R : Type) [CommRing R] [Algebra ℚ R] : Algebra ℚ (DualNumber R) := secondDualRatAlgebra R


theorem SecondShiftBand.read_cubic {q : SecondActualPrime} (h : SecondShiftBand q) :
    let v := secondV q
    let z := secondOriginalEvenRow
    let u := secondOriginalOddRow
    let A := secondDispScale
    let B := ratio29
    let R := secondPureIntercept
    ∃ c₁ c₂ d₂ : PencilSource, v c₁≤v A ∧ v c₂≤v A ∧ v d₂≤v B ∧
      (R.coeff 6).fst+z.x*c₁+z.x^2*c₂+z.x^3*(-8*actualSecondShiftedA)+z.f*z.u-z.x*z.s=0 ∧
      (R.coeff 5).snd+z.x*secondDispSlope.snd+z.x^2*d₂+z.x^3*(-8*secondFiniteShiftedB)+u.g*z.u-z.x*u.r=0 := by
  let H := h.bounds
  let A := secondDispScale
  let B := ratio29
  let v := secondV q
  let z := secondOriginalEvenRow
  let u := secondOriginalOddRow
  let Y := secondOriginalDualTarget
  let w := secondOriginalDualRow
  let T := sectionT Y w
  let V := vOf Y T
  let W := wOf Y T
  let g := secondFiniteValGrade v (v A) (v B) H.small.le
  let J := Y/ₘT
  let U := wbar V W
  let R₀ := shiftR0 J V
  let R₁ := shiftR1 J V U
  let R₂ := shiftR2 J V U
  let R₃ := shiftR3 J V U
  have hy : Centered Y 32 := by
    rw [show Y=secondOriginalDualTarget from rfl,←secondOriginalDual_target_eq]
    exact AffineB.F_top _
  have ht : SectionOK Y w T := sectionT_ok hy _
  obtain ⟨hT,hV,_,hW,_⟩ := h.grade
  have hTarget : g.Good Y := secondFinite_target_grade q A B H.small.le H.param H.big
  obtain ⟨_,h₁,h₂⟩ := pure_reciprocal_pair g hy ht.cent hTarget hT hV hW
  let A' := 2*W.coeff 2-V.coeff 6
  let B' := 2*W.coeff 1-V.coeff 5
  obtain ⟨hA',hB',_⟩ := second_dual_heads (hW 2).1 (hW 1).1 (hV 6).1 (hV 5).1
  change A'.fst=8*actualSecondShiftedA at hA'
  change B'.snd=8*secondFiniteShiftedB at hB'
  have hs : secondDispSlope=R₁.coeff 5 := by
    change dispSlope secondOriginalDualTarget secondDispInput secondDispEta=_
    unfold dispSlope
    simp only [second_disp_section.2]
    rfl
  dsimp only
  rw [hs]
  refine ⟨(R₁.coeff 6).fst,(R₂.coeff 6).fst,(R₂.coeff 5).snd,
    (h₁ 6).2,(h₂ 6).2,(h₂ 5).2,?_⟩
  obtain ⟨hl6,hl5⟩ := pure_reciprocal_top hy ht.cent
  change R₃.coeff 6= -A' at hl6
  change R₃.coeff 5= -B' at hl5
  have he6 := pure_reciprocal_original hy w 6 (by decide)
  have he5 := pure_reciprocal_original hy w 5 (by decide)
  have hE1 : (secS Y w).coeff 6=0 := congrFun secondOriginalDual_rows_zero (1:Fin 11)
  have hE2 : (secS Y w).coeff 5=0 := congrFun secondOriginalDual_rows_zero (2:Fin 11)
  change (secS Y w).coeff 6=R₀.coeff 6+w.x*R₁.coeff 6+w.x^2*R₂.coeff 6+w.x^3*R₃.coeff 6+
    w.f*w.u-w.x*w.s at he6
  change (secS Y w).coeff 5=R₀.coeff 5+w.x*R₁.coeff 5+w.x^2*R₂.coeff 5+w.x^3*R₃.coeff 5+
    w.g*w.u-w.x*w.r at he5
  rw [hE1,hl6] at he6
  rw [hE2,hl5] at he5
  have h1 := congrArg TrivSqZeroExt.fst he6
  have h2 := congrArg TrivSqZeroExt.snd he5
  obtain ⟨_,_,_,_,_,hx,_,hu,_⟩ := second_original_colors
  change w.x.snd=0 at hx
  change w.u.snd=0 at hu
  simp only [TrivSqZeroExt.fst_zero,TrivSqZeroExt.fst_add,TrivSqZeroExt.fst_sub,
    TrivSqZeroExt.fst_neg,TrivSqZeroExt.fst_mul,TrivSqZeroExt.fst_pow,hA'] at h1
  simp only [TrivSqZeroExt.snd_zero,TrivSqZeroExt.snd_add,TrivSqZeroExt.snd_sub,
    TrivSqZeroExt.snd_neg,TrivSqZeroExt.fst_mul,
    show ∀ a b : DualNumber PencilSource, (a*b).snd=a.fst*b.snd+a.snd*b.fst from fun _ _ => rfl,
    pow_succ,pow_zero,hx,hu,hB',one_mul,zero_mul,mul_zero,zero_add,add_zero] at h2
  constructor
  · rw [neg_mul]
    exact h1.symm
  simpa only [secondOriginalEvenRow,secondOriginalOddRow,pow_succ,pow_zero,one_mul,neg_mul]
    using h2.symm


#print axioms SecondShiftBand.read_cubic

end
end MultiplicationBudget.BReflection.Semilinear

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open Polynomial MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB MultiplicationBudget.StagesB
open MF25.ReflectionSixthPacket.RatJet MultiplicationBudget.BReflection.TransferBase64
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 28000

variable {K : Type} [Field K]

theorem disp_scale_cubic (s x u f g a b R S P Q H J r A B : K)
    (hs : s≠0) (hb : B≠0) (hA : A=s⁻¹)
    (hp : R+x*P+x^2*Q+x^3*(-8*a)+f*u-x*s=0)
    (hq : S+x*H+x^2*J+x^3*(-8*b)+g*u-x*r=0) :
    let X := s^2*x
    R/A+x*(P/A)+x^2*(Q/A)-x^3*(8*(a/A))+f/A*u-X=0 ∧
    s^2*S/B=X*(r/B)-(X*(H/B)+X*x*(J/B)-X*x^2*(8*(b/B))+s^2*g/B*u) := by
  subst A
  dsimp only
  constructor
  · linear_combination (norm := (field_simp;ring)) s*hp
  linear_combination (norm := (field_simp;ring)) s^2/B*hq

#print axioms disp_scale_cubic
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole

namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare IsDedekindDomain
open MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 22000
set_option synthInstance.maxHeartbeats 180000

local instance insideShiftPureRows10 : Algebra PencilField PencilSource := pencilAlgebra familyTwo familyTwo_injective
local instance insideShiftPureRows11 : Algebra PencilBase PencilSource := pencilBaseAlgebra familyTwo familyTwo_injective
local instance insideShiftPureRows12 : IsScalarTower PencilBase PencilField PencilSource := pencilTower familyTwo familyTwo_injective
local instance insideShiftPureRows13 : Module.Finite PencilField PencilSource := actualPencilFinite familyTwo familyTwo_injective
local instance insideShiftPureRows14 : Algebra.IsSeparable PencilField PencilSource := inferInstance
local instance insideShiftPureRows15 : Module.IsTorsionFree PencilBase PencilSource :=
  .trans_faithfulSMul PencilBase PencilField PencilSource
local notation "C₂" => SecondOriginalIntegral
local instance insideShiftPureRows16 : IsDedekindDomain C₂ :=
  IsIntegralClosure.isDedekindDomain PencilBase PencilField PencilSource C₂
local instance insideShiftPureRows17 : IsFractionRing C₂ PencilSource :=
  integralClosure.isFractionRing_of_finite_extension PencilField PencilSource


open MultiplicationBudget.PencilTwist
open MultiplicationBudget.PencilTwist.Terminal SecondPole
local instance insideShiftPureRows18 (R : Type) [CommRing R] [Algebra ℚ R] : Algebra ℚ (DualNumber R) := secondDualRatAlgebra R


open MF25.ReflectionSixthPacket.RatJet

theorem SecondShiftBand.sixth {q : SecondActualPrime} (w : SecondShiftBand q) :
    DispRed q ((secondPureIntercept.coeff 6).fst/secondDispScale)
      (dispValue (secondDispArgs q) dispSourceB) := by
  let Y := secondOriginalDualTarget
  let T := dispBaseT
  let V := dispBaseV
  let P := dispBaseP
  have hy : Centered Y 32 := by
    change Centered secondOriginalDualTarget 32
    rw [←secondOriginalDual_target_eq]
    exact AffineB.F_top _
  have hT : SectionOK Y secondOriginalDualRow T := sectionT_ok hy _
  have h9 : (pOf Y T).coeff 9=(vOf Y T).coeff 6*(pOf Y T).coeff 11 := by
    rw [hT.P9,hT.P11,mul_assoc]
  have he := low_cut_intercept hy hT.cent hT.P10 h9 3
  change cut V P 6=secondPureIntercept.coeff 6+P.coeff 11*(V.coeff 3-V.coeff 5*V.coeff 6) at he
  have hh : secondDispHigh 6=cut V P 6 := by
    change dispIntercept (vOf Y (finiteLowT Y secondDispInput secondDispEta))
      (pOf Y (finiteLowT Y secondDispInput secondDispEta)) 6=cut V P 6
    rw [second_disp_section.2]
    change P.coeff 6-V.coeff 6*P.coeff 8=P.coeff 6-P.coeff 8*V.coeff 6
    rw [mul_comm]
  have h := w.high_entries.2.1
  rw [hh,he,TrivSqZeroExt.fst_add,TrivSqZeroExt.fst_mul,
    show (P.coeff 11).fst=0 from (w.grade.2.2.1 11).1,zero_mul,add_zero] at h
  exact h

#print axioms SecondShiftBand.sixth



open MF25.ReflectionSixthPacket.RatJet

theorem SecondShiftBand.scaled_pure {q : SecondActualPrime} (w : SecondShiftBand q) :
    let x := secondDispArgs q
    let s := secondOriginalEvenRow.s
    dispValue x dispSourceB+x 2*x 6-x 4=0 ∧
    DispRed q (s^2*(secondPureIntercept.coeff 5).snd/ratio29)
      (-(x 4*dispValue x chartPacked044Value681+x 3*x 6)) := by
  let V := secondV q
  let z := secondOriginalEvenRow
  let u := secondOriginalOddRow
  let A := secondDispScale
  let B := ratio29
  let x := secondDispArgs q
  obtain ⟨p,d,j,hp,hd,hj,h₀,h₁⟩ := w.read_cubic
  obtain ⟨h,h'⟩ := disp_scale_cubic z.s z.x z.u z.f u.g actualSecondShiftedA secondFiniteShiftedB
    _ _ p d secondDispSlope.snd j u.r A B w.s_ne w.bounds.hb0 rfl h₀ h₁
  obtain ⟨_,hf,hg,hX,_,hu,_,_,hr⟩ := w.read_norm
  have hA : DispRed q A 0 := DispRed.small w.bounds.small
  have hx : DispRed q z.x 0 := by
    refine (hX.mul (hA.pow 2)).via ?_ (by ring)
    change z.x=z.s^2*z.x*(z.s⁻¹)^2
    have hs : z.s≠0 := w.s_ne
    field_simp
  have hr' : DispRed q (u.r/B) 0 := by
    refine (hr.mul (hA.pow 2)).via ?_ (by ring)
    change u.r/B=z.s^2*u.r/B*(z.s⁻¹)^2
    have hs : z.s≠0 := w.s_ne
    have hb : B≠0 := w.bounds.hb0
    field_simp
  have hB : V B=1 := ratio29_unit q
  have vp := pos_iff_ne_zero.mpr ((_root_.map_ne_zero V).mpr w.bounds.ha0)
  have hP := DispRed.here (show V (p/A)≤1 by rw [map_div₀];exact (div_le_one₀ vp).mpr hp)
  have hD := DispRed.here (show V (d/A)≤1 by rw [map_div₀];exact (div_le_one₀ vp).mpr hd)
  have hJ := DispRed.here (show V (j/B)≤1 by rw [map_div₀,hB,div_one];exact hj.trans hB.le)
  have h8 : DispRed q 8 8 := DispRed.num q 8
  have hS : DispRed q (secondDispSlope.snd/B) (dispValue x chartPacked044Value681) :=
    ⟨(second_disp_slope q A B w.bounds).1,w.slope_residue⟩
  have hβ : DispRed q (secondFiniteShiftedB/B) (-1) := by
    have hβ' := (second_shift_scales q w.good w.a w.d w.f w.s).2.2.2.1
    rw [shiftb_physical] at hβ'
    have h1 : DispRed q 1 1 := by simpa only [Nat.cast_one] using DispRed.num q 1
    exact ((DispRed.small hβ').sub h1).via (by ring) (by ring)
  have hred := (((((w.sixth.add (hx.mul hP)).add ((hx.pow 2).mul hD)).sub
    ((hx.pow 3).mul (h8.mul w.alpha))).add (hf.mul hu)).sub hX).vanish h
  constructor
  · simpa only [zero_pow (by decide : (2:ℕ)≠0),zero_pow (by decide : (3:ℕ)≠0),
      zero_mul,add_zero,sub_zero] using hred
  refine ((hX.mul hr').sub ((((hX.mul hS).add ((hX.mul hx).mul hJ)).sub
    ((hX.mul (hx.pow 2)).mul (h8.mul hβ))).add (hg.mul hu))).via h' ?_
  ring

#print axioms SecondShiftBand.scaled_pure

end
end MultiplicationBudget.BReflection.Semilinear
