import SecondPoleLinkShiftHighRead
import SecondPoleLinkShiftRefined
import SecondPoleLinkDualHeads
import SecondFiniteActualEtaAll
import SecondPoleLinkShiftFinish
import SecondPoleLinkShiftReduce
import SecondPoleLinkCubicOriginal
import SecondPoleLinkJetDivide

namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare IsDedekindDomain
open MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
noncomputable section
set_option maxHeartbeats 440000
set_option maxRecDepth 22000
set_option synthInstance.maxHeartbeats 180000

local instance insideShiftBounded1 : Algebra PencilField PencilSource := pencilAlgebra familyTwo familyTwo_injective
local instance insideShiftBounded2 : Algebra PencilBase PencilSource := pencilBaseAlgebra familyTwo familyTwo_injective
local instance insideShiftBounded3 : IsScalarTower PencilBase PencilField PencilSource := pencilTower familyTwo familyTwo_injective
local instance insideShiftBounded4 : Module.Finite PencilField PencilSource := actualPencilFinite familyTwo familyTwo_injective
local instance insideShiftBounded5 : Algebra.IsSeparable PencilField PencilSource := inferInstance
local instance insideShiftBounded6 : Module.IsTorsionFree PencilBase PencilSource :=
  .trans_faithfulSMul PencilBase PencilField PencilSource
local notation "C₂" => SecondOriginalIntegral
local instance insideShiftBounded7 : IsDedekindDomain C₂ :=
  IsIntegralClosure.isDedekindDomain PencilBase PencilField PencilSource C₂
local instance insideShiftBounded8 : IsFractionRing C₂ PencilSource :=
  integralClosure.isFractionRing_of_finite_extension PencilField PencilSource


open MultiplicationBudget.PencilTwist
open MultiplicationBudget.PencilTwist.Terminal SecondPole
local instance insideShiftBounded9 (R : Type) [CommRing R] [Algebra ℚ R] : Algebra ℚ (DualNumber R) := secondDualRatAlgebra R


theorem second_disp_section :
    let w := secondOriginalDualRow
    let Y := secondOriginalDualTarget
    let T := sectionT Y w
    secondDispEta=(pOf Y T).coeff 11 ∧ finiteLowT Y secondDispInput secondDispEta=T := by
  let w := secondOriginalDualRow
  let Y := secondOriginalDualTarget
  let T := sectionT Y w
  let v := secondDispInput
  have hy : Centered Y 32 := by
    change Centered secondOriginalDualTarget 32
    rw [←secondOriginalDual_target_eq]
    exact AffineB.F_top _
  have h : 3*hOf Y (sectionT Y v)=3*hOf Y T :=
    (actual_second_H_constant hy v).2.2.2.2.trans (actual_second_H_constant hy w).2.2.2.2.symm
  have h3 : algebraMap ℚ (DualNumber PencilSource) (1/3)*3=1 := by
    rw [←map_ofNat (algebraMap ℚ (DualNumber PencilSource)) 3,←map_mul]
    norm_num
  have hh : hOf Y (sectionT Y v)=hOf Y T := by
    calc
      _ = (algebraMap ℚ (DualNumber PencilSource) (1/3)*3)*hOf Y (sectionT Y v) := by rw [h3,one_mul]
      _ = _ := by rw [mul_assoc,h,←mul_assoc,h3,one_mul]
  constructor
  · change w.x*hOf Y (sectionT Y v)=(pOf Y T).coeff 11
    rw [hh,(sectionT_ok hy w).P11]
  change sectionT Y {v with x:=0}+C (-half secondDispEta)*X^3=sectionT Y w
  rw [actual_original_x_section hy w]
  change sectionT Y v+C (-half secondDispEta)*X^3=sectionT Y v-C (half secondDispEta)*X^3
  rw [map_neg]
  ring

def secondDispScale := secondOriginalEvenRow.s⁻¹

theorem second_disp_bounds (q : SecondActualPrime) (hq : secondGood q)
    (ho : Odd (secondInertia q))
    (ha : secondV q secondOriginalEvenRow.a≤1)
    (hd : secondV q secondOriginalEvenRow.d≤1)
    (hf : secondV q secondOriginalEvenRow.f≤1)
    (hs : max 1 (secondV q secondOriginalEvenRow.t)<secondV q secondOriginalEvenRow.s)
    (ht : secondV q secondOriginalEvenRow.t≤1) :
    DispBounds q secondDispScale ratio29 ∧
    secondV q secondOriginalEvenRow.f=secondV q secondDispScale := by
  let A := secondDispScale
  let B := ratio29
  let V := secondV q
  let z := secondOriginalEvenRow
  let u := secondOriginalOddRow
  have H := second_shift_outer_frame q hq ho ha hd hf hs
  have H' := second_shift_weighted_frame q hq ho ha hd hf hs
  dsimp only at H H'
  rw [max_eq_left ht,one_pow] at H H'
  obtain ⟨hs',hf',ha',hp,_,_,hx,hb,_,_,hg,_⟩ := H
  have hB : V B=1 := ratio29_unit q
  have hb0 : B≠0 := (_root_.map_ne_zero V).mp (by rw [hB];exact one_ne_zero)
  have hsp := zero_lt_one.trans hs'
  have ha0 : A≠0 := inv_ne_zero ((_root_.map_ne_zero V).mp hsp.ne')
  have hA : V A<1 := by
    change V z.s⁻¹<1
    rw [map_inv₀]
    exact inv_lt_one_of_one_lt₀ hs'
  have hF : V z.f=V A := by
    change V z.f=V z.s⁻¹
    rw [map_inv₀,←one_div,eq_div_iff hsp.ne',mul_comm]
    exact hf'
  have hp' := hp.trans_eq hF
  have ha' := ha'.trans_eq hF
  have hb' := hb.trans_eq hB.symm
  have hg' := hg.le.trans_eq hB.symm
  obtain ⟨_,_,hv,hP,hw,_⟩ := second_undisplaced_grade q A B ha0 hb0 hA.le hp'
    hB.ge ha' hb' hd hF.le hg'
  obtain ⟨_,_,_,_,hξ,_⟩ := second_dual_heads (hw 2).1 (hw 1).1 (hv 6).1 (hv 5).1
  have hX : V z.x<1 := by
    rw [map_mul] at hx
    exact (le_mul_of_one_le_right zero_le hs'.le).trans_lt (hx.trans_lt (hF.trans_lt hA))
  have hH : V secondFiniteActualH.snd≤V A*V B :=
    secondFinite_actual_H_bound q A B hA.le hp' hB.ge ha' hb'
  refine ⟨⟨ha0,hb0,hA,hp',hB.ge,ha',hb',hd,hF.le,hg',ht,H'.1,?_,?_⟩,hF⟩
  · rw [second_disp_section.1]
    exact (hP 11).1
  have he : V (z.x*secondFiniteActualH.snd)<V A*V B := by
    rw [map_mul]
    have h := pos_iff_ne_zero.mpr ((_root_.map_ne_zero V).mpr ha0)
    exact (mul_le_mul_of_nonneg_left hH zero_le).trans_lt
      (mul_lt_of_lt_one_left (mul_pos h (by rw [hB];exact zero_lt_one)) hX)
  rw [hξ,map_mul,show V 3=1 by simpa using secondAdic_nat_unit q 3 (by decide),one_mul] at he
  rw [second_disp_section.1]
  exact he

#print axioms second_disp_section
#print axioms secondDispScale
#print axioms second_disp_bounds

end
end MultiplicationBudget.BReflection.Semilinear



namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare IsDedekindDomain
open MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
noncomputable section
set_option maxHeartbeats 440000
set_option maxRecDepth 22000
set_option synthInstance.maxHeartbeats 180000

local instance insideShiftActual1 : Algebra PencilField PencilSource := pencilAlgebra familyTwo familyTwo_injective
local instance insideShiftActual2 : Algebra PencilBase PencilSource := pencilBaseAlgebra familyTwo familyTwo_injective
local instance insideShiftActual3 : IsScalarTower PencilBase PencilField PencilSource := pencilTower familyTwo familyTwo_injective
local instance insideShiftActual4 : Module.Finite PencilField PencilSource := actualPencilFinite familyTwo familyTwo_injective
local instance insideShiftActual5 : Algebra.IsSeparable PencilField PencilSource := inferInstance
local instance insideShiftActual6 : Module.IsTorsionFree PencilBase PencilSource :=
  .trans_faithfulSMul PencilBase PencilField PencilSource
local notation "C₂" => SecondOriginalIntegral
local instance insideShiftActual7 : IsDedekindDomain C₂ :=
  IsIntegralClosure.isDedekindDomain PencilBase PencilField PencilSource C₂
local instance insideShiftActual8 : IsFractionRing C₂ PencilSource :=
  integralClosure.isFractionRing_of_finite_extension PencilField PencilSource


open MultiplicationBudget.PencilTwist
open MultiplicationBudget.PencilTwist.Terminal SecondPole
local instance insideShiftActual9 (R : Type) [CommRing R] [Algebra ℚ R] : Algebra ℚ (DualNumber R) := secondDualRatAlgebra R

open MF25.ReflectionSixthPacket.RatJet

/-- The remaining domain after excluding unbounded t. -/
structure SecondShiftBand (q : SecondActualPrime) : Prop where
  good : secondGood q
  odd : Odd (secondInertia q)
  a : secondV q secondOriginalEvenRow.a≤1
  d : secondV q secondOriginalEvenRow.d≤1
  f : secondV q secondOriginalEvenRow.f≤1
  s : max 1 (secondV q secondOriginalEvenRow.t)<secondV q secondOriginalEvenRow.s
  t : secondV q secondOriginalEvenRow.t≤1

def secondDispParams (q : SecondActualPrime) : Fin 10→secondK q :=
  let z := secondOriginalEvenRow
  let u := secondOriginalOddRow
  let r := takeResidue (primeToField (secondIdeal q))
  let m := secondDispChart q secondDispScale ratio29
  ![m 0,r (z.s^2*(shiftb/ratio29+1)),m 2,r (z.s^2*u.g/ratio29),r (z.s^2*z.x),
    m 5,r z.u,m 7,r (trueParam/secondDispScale),r (z.s^2*u.r/ratio29)]

def secondDispArgs (q : SecondActualPrime) :=
  shiftArgs (secondShiftLabels q) (dispFill (secondShiftLabels q) (secondDispParams q))

theorem SecondShiftBand.bounds {q : SecondActualPrime} (w : SecondShiftBand q) :
    DispBounds q secondDispScale ratio29 :=
  (second_disp_bounds q w.good w.odd w.a w.d w.f w.s w.t).1

theorem SecondShiftBand.label29 {q : SecondActualPrime} (w : SecondShiftBand q) :
    secondDispY q secondDispScale ratio29 29=24 := by
  have h := second_shift_chart_target q secondDispScale w.bounds.ha0 w.bounds.param 29
  dsimp only at h
  change secondDispY q secondDispScale ratio29 29=
    _^(dst₂ (29:Fin 31)%2)*secondY q 29/(shiftRatio (secondY q))^((29:Fin 31).val%2) at h
  rw [h,show dst₂ (29:Fin 31)%2=0 by decide,show (29:Fin 31).val%2=1 by decide,
    pow_zero,pow_one,one_mul]
  exact (div_eq_iff (second_take_29 q).2).mpr (by unfold shiftRatio;ring)

theorem SecondShiftBand.match_values {q : SecondActualPrime} (w : SecondShiftBand q) (p : RP) :
    evalR 41 (secondDispChart q secondDispScale ratio29) p=dispValue (secondDispArgs q) p := by
  let V := secondV q
  let i := primeToField (secondIdeal q)
  let r := takeResidue i
  let z := secondOriginalEvenRow
  let u := secondOriginalOddRow
  let Y := secondDispY q secondDispScale ratio29
  let X := secondDispW q secondDispScale ratio29
  let a := secondDispParams q
  let d := r z.d
  have hi := primeToField_injective (secondIdeal q)
  have hv : ∀ x, (∃ b, i b=x) ↔ V x≤1 := second_scalar_local_iff q
  obtain ⟨_,_,_,hβ,_,_,_,_,_,hg,_⟩ := second_shift_scales q w.good w.a w.d w.f w.s
  have hρ : V ratio29=1 := ratio29_unit q
  have hB : u.b=shiftb+9*ratio29 := by
    rw [shiftb_physical,secondFiniteShiftedB,ratio29,
      show algebraMap ℚ PencilSource (3/8)=3/8 by norm_num]
    change u.b=u.b-3/8*secondOriginalTargetLabels 29+9*(secondOriginalTargetLabels 29/24)
    ring
  have hb : r (u.b/ratio29)=8 := by
    have h : u.b/ratio29-8=shiftb/ratio29+1 := by
      rw [hB]
      have h' := w.bounds.hb0
      field_simp
      ring
    have h8 : V (8:PencilSource)=1 := secondAdic_nat_unit q 8 (by decide)
    exact (take_gap V i hi hv h8.le (by rw [h];exact hβ)).trans (take_natural i hi 8)
  have hb' : X 1-algebraMap ℚ (secondK q) (3/8)*Y 29= -1 := by
    change r (u.b/ratio29)-algebraMap ℚ (secondK q) (3/8)*secondDispY q secondDispScale ratio29 29= -1
    rw [hb,w.label29]
    norm_num
  have hg' : X 4=0 := by
    change r (u.g/ratio29)=0
    exact take_small V i hi hv _ (by rwa [map_div₀,hρ,div_one])
  have hs : X 7=0 := by
    change r (0/secondDispScale)=0
    rw [zero_div]
    exact take_zero i hi
  have hr : X 8=0 := by
    change r (0/ratio29)=0
    rw [zero_div]
    exact take_zero i hi
  have h29 : secondY q 29≠0 := by
    intro h
    exact (second_take_29 q).2 (by rw [shiftRatio,h,zero_div])
  have hc := second_shift_cubic_residue q w.good w.a w.d w.f w.s
  exact disp_match (secondY q) Y d a X h29 hc
    (second_shift_chart_target q secondDispScale w.bounds.ha0 w.bounds.param) rfl hb' rfl rfl hg'
    rfl rfl hs hr (second_disp_w9 q secondDispScale ratio29 w.bounds) p

theorem SecondShiftBand.finite_term {q : SecondActualPrime} (w : SecondShiftBand q) :
    secondDispParams q 2=dispF (secondShiftLabels q) (secondDispParams q 5) := by
  obtain ⟨_,h,_⟩ := second_shift_finite_heads q w.good w.a w.d w.f w.s w.t
  let r := takeResidue (primeToField (secondIdeal q))
  let z := secondOriginalEvenRow
  change r (z.f/z.s⁻¹)=dispF (secondShiftLabels q) (r z.t)
  rw [div_inv_eq_mul,mul_comm]
  exact h

#print axioms SecondShiftBand
#print axioms secondDispParams
#print axioms secondDispArgs
#print axioms SecondShiftBand.bounds
#print axioms SecondShiftBand.label29
#print axioms SecondShiftBand.match_values
#print axioms SecondShiftBand.finite_term

end
end MultiplicationBudget.BReflection.Semilinear



namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare IsDedekindDomain
open MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
noncomputable section
set_option maxHeartbeats 440000
set_option maxRecDepth 22000
set_option synthInstance.maxHeartbeats 180000

local instance insideShiftParams1 : Algebra PencilField PencilSource := pencilAlgebra familyTwo familyTwo_injective
local instance insideShiftParams2 : Algebra PencilBase PencilSource := pencilBaseAlgebra familyTwo familyTwo_injective
local instance insideShiftParams3 : IsScalarTower PencilBase PencilField PencilSource := pencilTower familyTwo familyTwo_injective
local instance insideShiftParams4 : Module.Finite PencilField PencilSource := actualPencilFinite familyTwo familyTwo_injective
local instance insideShiftParams5 : Algebra.IsSeparable PencilField PencilSource := inferInstance
local instance insideShiftParams6 : Module.IsTorsionFree PencilBase PencilSource :=
  .trans_faithfulSMul PencilBase PencilField PencilSource
local notation "C₂" => SecondOriginalIntegral
local instance insideShiftParams7 : IsDedekindDomain C₂ :=
  IsIntegralClosure.isDedekindDomain PencilBase PencilField PencilSource C₂
local instance insideShiftParams8 : IsFractionRing C₂ PencilSource :=
  integralClosure.isFractionRing_of_finite_extension PencilField PencilSource


open MultiplicationBudget.PencilTwist
open MultiplicationBudget.PencilTwist.Terminal SecondPole
local instance insideShiftParams9 (R : Type) [CommRing R] [Algebra ℚ R] : Algebra ℚ (DualNumber R) := secondDualRatAlgebra R


theorem SecondShiftBand.alpha {q : SecondActualPrime} (w : SecondShiftBand q) :
    DispRed q (actualSecondShiftedA/secondDispScale) (secondDispArgs q 0) := by
  let A := secondDispScale
  let Y := secondOriginalTargetLabels
  have hy : secondV q (Y 30/A)≤1 := by
    have hp := pos_iff_ne_zero.mpr ((_root_.map_ne_zero (secondV q)).mpr w.bounds.ha0)
    change secondV q (secondOriginalTargetLabels 30/secondDispScale)≤1
    rw [map_div₀,secondAdic_target_exact,show dst₂ (30:Fin 31)%2=1 by decide,pow_one]
    exact (div_le_one₀ hp).mpr w.bounds.param
  let z := secondOriginalEvenRow
  have ha : secondV q (z.a/A)≤1 := by
    rw [map_div₀]
    exact (div_le_one₀ (pos_iff_ne_zero.mpr ((_root_.map_ne_zero (secondV q)).mpr w.bounds.ha0))).mpr
      w.bounds.a
  have hc : DispRed q (3/8) (algebraMap ℚ (secondK q) (3/8)) := by
    rw [show algebraMap ℚ (secondK q) (3/8)=3/8 by norm_num]
    exact (DispRed.num q 3).div (DispRed.num q 8) (by norm_num)
  refine ((DispRed.here ha).sub (hc.mul (DispRed.here hy))).via ?_ rfl
  unfold actualSecondShiftedA
  rw [show algebraMap ℚ PencilSource (3/8)=3/8 by norm_num]
  change (z.a-3/8*Y 30)/A=z.a/A-3/8*(Y 30/A)
  ring

theorem SecondShiftBand.read_norm {q : SecondActualPrime} (w : SecondShiftBand q) :
    let z := secondOriginalEvenRow
    let u := secondOriginalOddRow
    let m := secondDispArgs q
    let B := ratio29
    DispRed q (z.s^2*(shiftb/B+1)) (m 1) ∧
    DispRed q (z.f/secondDispScale) (m 2) ∧ DispRed q (z.s^2*u.g/B) (m 3) ∧
    DispRed q (z.s^2*z.x) (m 4) ∧ DispRed q z.t (m 5) ∧ DispRed q z.u (m 6) ∧
    DispRed q z.c (m 7) ∧ DispRed q (trueParam/secondDispScale) (m 8) ∧
    DispRed q (z.s^2*u.r/B) (m 9) := by
  let V := secondV q
  let A := secondDispScale
  let B := ratio29
  let z := secondOriginalEvenRow
  let u := secondOriginalOddRow
  have h := second_shift_outer_frame q w.good w.odd w.a w.d w.f w.s
  have h' := second_shift_weighted_frame q w.good w.odd w.a w.d w.f w.s
  dsimp only at h h'
  rw [max_eq_left w.t,one_pow] at h
  rw [max_eq_left w.t,one_pow,one_pow,one_mul] at h'
  obtain ⟨_,hf,_,_,_,hu,hx,_⟩ := h
  obtain ⟨hc,hr,hb,hg⟩ := h'
  have hB : V B=1 := ratio29_unit q
  have hA := pos_iff_ne_zero.mpr ((_root_.map_ne_zero V).mpr w.bounds.ha0)
  have hm : V (z.s^2*z.x)≤1 := by
    rw [show z.s^2*z.x=z.s*(z.x*z.s) by ring,map_mul]
    exact (mul_le_mul_of_nonneg_left hx zero_le).trans hf.le
  have hn : V (z.s^2*u.r/B)≤1 := by
    rw [map_div₀,hB,div_one,map_mul,map_pow,pow_two,mul_assoc]
    exact (mul_le_mul_of_nonneg_left hr zero_le).trans hf.le
  have hb' : V (z.s^2*(shiftb/B+1))≤1 := by rw [map_mul,map_pow];exact hb
  have hg' : V (z.s^2*u.g/B)≤1 := by rw [map_div₀,hB,div_one,map_mul,map_pow];exact hg
  have hf' : V (z.f/A)≤1 := by rw [map_div₀];exact (div_le_one₀ hA).mpr w.bounds.f
  have hp' : V (trueParam/A)≤1 := by rw [map_div₀];exact (div_le_one₀ hA).mpr w.bounds.param
  exact ⟨DispRed.here hb',DispRed.here hf',DispRed.here hg',DispRed.here hm,DispRed.here w.t,
    DispRed.here hu,DispRed.here hc,DispRed.here hp',DispRed.here hn⟩

#print axioms SecondShiftBand.alpha
#print axioms SecondShiftBand.read_norm

end
end MultiplicationBudget.BReflection.Semilinear
