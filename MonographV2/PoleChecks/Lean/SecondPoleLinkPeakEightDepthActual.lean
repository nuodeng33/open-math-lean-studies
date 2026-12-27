import SecondPoleLinkPeakExtraIdentity
import FirstPeakOcticLabelsForm
import SecondPoleLinkHighExpansion
import SecondPoleLinkPeakEightHead
import SecondPoleLinkPeakEightRegions
import SecondPoleLinkPeakTenOdd
import FirstPeakOcticLabelsGap
import SecondPoleLinkPeakEightDepthHeads

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.DeepOctic
open MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Label
noncomputable section
set_option maxHeartbeats 12000000
set_option maxRecDepth 50000
variable {K : Type} [Field K] [CharZero K]

/-- The physical even column equals L times the label-normalized
coordinate. The constant-shifted linear coefficient loses every d term. -/
theorem phi_formula (y : Fin 31→K) (u b L : K) :
    512*(L*secondPhi y L u b+L*u*(y 25-7*y 29*y 28/8)+b*L*(y 26-7*y 30*y 28/8)) =
      4*(L*u)*b*slopeMain (L*u) 0 (y 30) (y 28) L+
      L*(4*slopeRest (L*u) 0 (y 30) (y 29) (y 28) (y 27-7*y 30*y 29/8)
        (y 26) (y 25) (y 23) L-7*y 29*(y 30)^3*L^2)+
      1280*(L*u)^3*y 29-140*b*L^3*(y 30)^3 := by
  unfold secondPhi m27 slopeMain slopeRest
  ring

theorem psi_formula (y : Fin 31→K) (u b L d : K) :
    Window.Source.reduced ⟨L*u,b,d,L,y⟩-2*d*(L*secondPhi y L u b)+
      d^2*(120*(L*u)*b+L*(y 27-7*y 30*y 29/8))=
        L*(secondPsi y L u b) := by
  unfold Window.Source.reduced secondPsi secondPhi m27
  ring

#print axioms phi_formula
#print axioms psi_formula
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.DeepOctic


namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare IsDedekindDomain
open MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 22000
set_option synthInstance.maxHeartbeats 180000

local instance insidePeakEightGapRead1 : Algebra PencilField PencilSource := pencilAlgebra familyTwo familyTwo_injective
local instance insidePeakEightGapRead2 : Algebra PencilBase PencilSource := pencilBaseAlgebra familyTwo familyTwo_injective
local instance insidePeakEightGapRead3 : IsScalarTower PencilBase PencilField PencilSource := pencilTower familyTwo familyTwo_injective
local instance insidePeakEightGapRead4 : Module.Finite PencilField PencilSource := actualPencilFinite familyTwo familyTwo_injective
local instance insidePeakEightGapRead5 : Algebra.IsSeparable PencilField PencilSource := inferInstance
local instance insidePeakEightGapRead6 : Module.IsTorsionFree PencilBase PencilSource :=
  .trans_faithfulSMul PencilBase PencilField PencilSource
local notation "C₂" => SecondOriginalIntegral
local instance insidePeakEightGapRead7 : IsDedekindDomain C₂ :=
  IsIntegralClosure.isDedekindDomain PencilBase PencilField PencilSource C₂
local instance insidePeakEightGapRead8 : IsFractionRing C₂ PencilSource :=
  integralClosure.isFractionRing_of_finite_extension PencilField PencilSource


open MultiplicationBudget.PencilTwist
open MultiplicationBudget.PencilTwist.Terminal SecondPole
local instance insidePeakEightGapRead9 (R : Type) [CommRing R] [Algebra ℚ R] : Algebra ℚ (DualNumber R) := secondDualRatAlgebra R

open MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Label
open SecondPole.DeepOctic
local notation "Z" => secondOriginalEvenRow
local notation "Y₀" => secondOriginalOddRow
local notation "A₀" => actualSecondShiftedA
local notation "B₀" => secondFiniteShiftedB
local notation "U₀" => (A₀/trueParam)
local notation "μ" => secondOriginalEvenRow.d⁻¹


theorem second_param_nz : trueParam≠0 := fun e =>
  X_ne_zero ((IsFractionRing.injective PolySource PencilSource) (e.trans (map_zero _).symm))

theorem second_deep_m27 : m27 secondTrueY=secondN := by
  unfold m27 secondN
  ring

theorem second_deep_phi :
    secondFiniteActualH1.snd+(Z).d*secondFiniteActualH.snd=
      trueParam*secondPhi secondTrueY trueParam U₀ B₀ := by
  have p := phi_formula secondTrueY U₀ B₀ trueParam
  rw [mul_div_cancel₀ _ second_param_nz] at p
  have k := second_octic_split
  dsimp only [secondOcticMain,secondOcticRest,secondOcticSlope,Q,midSlot,topSlot,secondN] at k
  simp only [Bool.false_eq_true,ite_true,ite_false] at k
  linear_combination (k-p)/512

theorem second_deep_psi :
    secondFiniteActualH0.snd-2*(Z).d*secondFiniteActualH1.snd-
      (Z).d^2*secondFiniteActualH.snd-2*(Z).f*(Y₀).g/3=
        trueParam*(secondPsi secondTrueY trueParam U₀ B₀) := by
  have p := psi_formula secondTrueY U₀ B₀ trueParam (Z).d
  rw [mul_div_cancel₀ _ second_param_nz] at p
  change Window.Source.reduced secondWideRaw-2*(Z).d*(trueParam*secondPhi secondTrueY trueParam U₀ B₀)+
    (Z).d^2*(120*A₀*B₀+trueParam*secondN)=_ at p
  rw [←second_normal_top,←second_deep_phi] at p
  linear_combination p+second_wide_constant/3

theorem second_deep_cancel (dn : (Z).d≠0) :
    μ^2*secondFiniteActualH0.snd-2*(μ*secondFiniteActualH1.snd)-secondFiniteActualH.snd-
        2*(μ*(Z).f)*(μ*(Y₀).g)/3=
      μ*trueParam*(μ*(secondPsi secondTrueY trueParam U₀ B₀)) ∧
    μ*secondFiniteActualH1.snd+secondFiniteActualH.snd=
      μ*trueParam*secondPhi secondTrueY trueParam U₀ B₀ := by
  constructor
  · linear_combination (norm := (field_simp;ring)) μ^2*second_deep_psi
  linear_combination (norm := (field_simp;ring)) μ*second_deep_phi

#print axioms second_param_nz
#print axioms second_deep_m27
#print axioms second_deep_phi
#print axioms second_deep_psi
#print axioms second_deep_cancel

end
end MultiplicationBudget.BReflection.Semilinear


namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare IsDedekindDomain
open MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 22000
set_option synthInstance.maxHeartbeats 180000

local instance insidePeakEightDepthCalibration1 : Algebra PencilField PencilSource := pencilAlgebra familyTwo familyTwo_injective
local instance insidePeakEightDepthCalibration2 : Algebra PencilBase PencilSource := pencilBaseAlgebra familyTwo familyTwo_injective
local instance insidePeakEightDepthCalibration3 : IsScalarTower PencilBase PencilField PencilSource := pencilTower familyTwo familyTwo_injective
local instance insidePeakEightDepthCalibration4 : Module.Finite PencilField PencilSource := actualPencilFinite familyTwo familyTwo_injective
local instance insidePeakEightDepthCalibration5 : Algebra.IsSeparable PencilField PencilSource := inferInstance
local instance insidePeakEightDepthCalibration6 : Module.IsTorsionFree PencilBase PencilSource :=
  .trans_faithfulSMul PencilBase PencilField PencilSource
local notation "C₂" => SecondOriginalIntegral
local instance insidePeakEightDepthCalibration7 : IsDedekindDomain C₂ :=
  IsIntegralClosure.isDedekindDomain PencilBase PencilField PencilSource C₂
local instance insidePeakEightDepthCalibration8 : IsFractionRing C₂ PencilSource :=
  integralClosure.isFractionRing_of_finite_extension PencilField PencilSource


open MultiplicationBudget.PencilTwist
open MultiplicationBudget.PencilTwist.Terminal SecondPole
local instance insidePeakEightDepthCalibration9 (R : Type) [CommRing R] [Algebra ℚ R] : Algebra ℚ (DualNumber R) := secondDualRatAlgebra R

open MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Label
open SecondPole.DeepOctic
local notation "Z" => secondOriginalEvenRow
local notation "Y₀" => secondOriginalOddRow
local notation "A₀" => actualSecondShiftedA
local notation "B₀" => secondFiniteShiftedB
local notation "U₀" => (A₀/trueParam)
local notation "μ" => secondOriginalEvenRow.d⁻¹

open IsLocalRing SecondWide
variable {q : SecondActualPrime} {d : OcticFrame q}
local notation "ν" => secondV q
local notation "ι" => primeToField (secondIdeal q)
local notation "ρ" => residue (secondDVR q)
local notation "H₀" => secondFiniteActualH.snd


structure DepthCalibration (d : OcticFrame q) : Prop where
  valid : d.Valid μ μ
  face : d.DeepFace
  a : ν A₀=ν d.A
  b : ν B₀=ν d.B
  nzA : A₀≠0
  nzB : B₀≠0
  mixed : ν (A₀*B₀)=ν trueParam
  high : ν H₀<ν trueParam

theorem depth_small {a : secondDVR q} (h : ρ a=0) : ν (ι a)<1 := by
  apply lt_of_le_of_ne ((second_scalar_local_iff q _).mp ⟨a,rfl⟩)
  intro e
  exact ((residue_unit ν ι (primeToField_injective (secondIdeal q)) (second_scalar_local_iff q) a).mpr e) h

theorem OcticFrame.Valid.calibrate (h : d.Valid μ μ) (k : d.DeepFace) : DepthCalibration d := by
  have hi := primeToField_injective (secondIdeal q)
  have hv : ∀ x, (∃ y, ι y=x) ↔ ν x≤1 := second_scalar_local_iff q
  have ha : ν A₀=ν d.A := by
    have y := (residue_unit ν ι hi hv (d.a 0)).mp k.1
    rwa [show ι (d.a 0)=A₀/d.A from h.upper 0,map_div₀,div_eq_one_iff_eq ((_root_.map_ne_zero ν).mpr h.na)] at y
  have hb : ν B₀=ν d.B := by
    have y := (residue_unit ν ι hi hv (d.b 0)).mp k.2.1
    rwa [show ι (d.b 0)=B₀/d.B from h.lower 0,map_div₀,div_eq_one_iff_eq ((_root_.map_ne_zero ν).mpr h.nb)] at y
  have na := (_root_.map_ne_zero ν).mp (ha.trans_ne ((_root_.map_ne_zero ν).mpr h.na))
  have nb := (_root_.map_ne_zero ν).mp (hb.trans_ne ((_root_.map_ne_zero ν).mpr h.nb))
  have n : d.odd 5= -120*d.even 0*d.odd 0 := k.2.2.2.2.2.2.2.2.2.1
  have nz : d.odd 5≠0 := by
    rw [n]
    exact mul_ne_zero (mul_ne_zero (by norm_num) k.1) k.2.1
  have m := (residue_unit ν ι hi hv (d.b 5)).mp nz
  have a := h.na
  have b := h.nb
  have e5 : ι (d.b 5)=trueParam*secondN/(d.A*d.B) := by
    rw [show ι (d.b 5)=trueParam*secondN/d.A/d.B from h.lower 5]
    field_simp
  have pos := (_root_.map_ne_zero ν).mpr (mul_ne_zero h.na h.nb)
  rw [e5,map_div₀,div_eq_one_iff_eq pos,map_mul,(second_intermediate_units q).1,mul_one] at m
  have y : ρ d.topH=0 := by
    simp only [OcticFrame.topH,map_add,map_mul,map_ofNat]
    change 120*d.even 0*d.odd 0+d.odd 5=0
    rw [n]
    ring
  have z := depth_small (q:=q) y
  rw [h.recover.1,map_div₀,div_lt_one₀ (pos_of_ne_zero pos),←m] at z
  refine ⟨h,k,ha,hb,na,nb,?_,z⟩
  rw [map_mul,ha,hb,m,map_mul]

#print axioms DepthCalibration
#print axioms depth_small
#print axioms OcticFrame.Valid.calibrate

end
end MultiplicationBudget.BReflection.Semilinear


namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare IsDedekindDomain
open MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 22000
set_option synthInstance.maxHeartbeats 180000

local instance insidePeakEightDepthGap1 : Algebra PencilField PencilSource := pencilAlgebra familyTwo familyTwo_injective
local instance insidePeakEightDepthGap2 : Algebra PencilBase PencilSource := pencilBaseAlgebra familyTwo familyTwo_injective
local instance insidePeakEightDepthGap3 : IsScalarTower PencilBase PencilField PencilSource := pencilTower familyTwo familyTwo_injective
local instance insidePeakEightDepthGap4 : Module.Finite PencilField PencilSource := actualPencilFinite familyTwo familyTwo_injective
local instance insidePeakEightDepthGap5 : Algebra.IsSeparable PencilField PencilSource := inferInstance
local instance insidePeakEightDepthGap6 : Module.IsTorsionFree PencilBase PencilSource :=
  .trans_faithfulSMul PencilBase PencilField PencilSource
local notation "C₂" => SecondOriginalIntegral
local instance insidePeakEightDepthGap7 : IsDedekindDomain C₂ :=
  IsIntegralClosure.isDedekindDomain PencilBase PencilField PencilSource C₂
local instance insidePeakEightDepthGap8 : IsFractionRing C₂ PencilSource :=
  integralClosure.isFractionRing_of_finite_extension PencilField PencilSource


open MultiplicationBudget.PencilTwist
open MultiplicationBudget.PencilTwist.Terminal SecondPole
local instance insidePeakEightDepthGap9 (R : Type) [CommRing R] [Algebra ℚ R] : Algebra ℚ (DualNumber R) := secondDualRatAlgebra R

open MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Label
open SecondPole.DeepOctic
local notation "Z" => secondOriginalEvenRow
local notation "Y₀" => secondOriginalOddRow
local notation "A₀" => actualSecondShiftedA
local notation "B₀" => secondFiniteShiftedB
local notation "U₀" => (A₀/trueParam)
local notation "μ" => secondOriginalEvenRow.d⁻¹

open IsLocalRing SecondWide
variable {q : SecondActualPrime} {d : OcticFrame q}
local notation "ν" => secondV q
local notation "ι" => primeToField (secondIdeal q)
local notation "ρ" => residue (secondDVR q)
local notation "H₀" => secondFiniteActualH.snd


theorem DispRed.sees {x : PencilSource} {t : secondK q} (h : DispRed q x t) :
    Sees (ν).valuationSubring (secondTenK q).toRingHom x t := by
  obtain ⟨a,e⟩ := (second_scalar_local_iff q _).mpr h.bound
  change ι a=x at e
  have y : ρ a=t := (take_from ι (primeToField_injective (secondIdeal q)) a).symm.trans
    ((congrArg (takeResidue ι) e).trans h.val)
  refine ⟨secondTenRing q a,e,?_⟩
  rw [←y]
  rfl

theorem depth_label (j : Fin 31) : DispRed q (secondTrueY j) (secondY q j) :=
  ⟨(secondAdic_trueLabels_unit q j).le,second_residue_ground q j⟩

theorem DepthCalibration.ratio (h : DepthCalibration d) :
    DispRed q (U₀*B₀) (-(m27 (secondY q))/120) := by
  have y := depth_label (q:=q)
  have n : DispRed q secondN (m27 (secondY q)) := by
    rw [←second_deep_m27]
    exact (y 27).sub (((((DispRed.digit q 7).mul (y 29)).mul (y 30))).div
      (DispRed.digit q 8) (by norm_num))
  have z : DispRed q (H₀/trueParam) 0 := DispRed.small (by
    rw [map_div₀,div_lt_one₀ ((ν).pos_iff.mpr second_param_nz)]
    exact h.high)
  refine ((z.sub n).div (DispRed.digit q 120) (by norm_num)).via ?_ (by ring)
  have nn := second_param_nz
  rw [second_normal_top]
  field_simp
  ring

theorem DepthCalibration.label_gap (h : DepthCalibration d) (o : Odd (secondInertia q)) :
    ν (μ*secondPsi secondTrueY trueParam U₀ B₀)<ν (secondPhi secondTrueY trueParam U₀ B₀) := by
  have t := (ν).isEquiv_valuation_valuationSubring
  have s := h.valid
  obtain ⟨ai,f⟩ := second_ten_odd_labels q o
  have c : Context (ν).valuationSubring (secondTenK q).toRingHom (secondY q) secondTrueY
      trueParam U₀ B₀ := by
    refine ⟨ai,f,fun j=>(depth_label j).sees,h.ratio.sees,
      t.lt_one_iff_lt_one.mp (secondAdic_trueParam_small q),?_⟩
    intro u
    exact ⟨_,(DispRed.here (q:=q) (t.le_one_iff_le_one.mpr u)).sees⟩
  apply t.lt_iff_lt.mpr
  apply second_gap c (t.lt_one_iff_lt_one.mp s.scale.less)
  · apply t.lt_one_iff_lt_one.mp
    rw [mul_div_cancel₀ _ second_param_nz,map_mul,map_pow,h.a]
    exact s.small
  rw [mul_div_cancel₀ _ second_param_nz]
  intro e
  exact s.odd (h.a.symm.trans (t.eq_one_iff_eq_one.mpr e))

theorem DepthCalibration.unnormalized (h : DepthCalibration d) (o : Odd (secondInertia q)) :
    ν (μ^2*secondFiniteActualH0.snd-2*(μ*secondFiniteActualH1.snd)-H₀-2*(μ*(Z).f)*(μ*(Y₀).g)/3)<
      ν (μ*secondFiniteActualH1.snd+H₀) := by
  obtain ⟨a,b⟩ := second_deep_cancel (OcticScale.pole h.valid.scale.peak).1
  rw [a,b,map_mul ν (μ*trueParam),map_mul ν (μ*trueParam)]
  exact mul_lt_mul_of_pos_left (h.label_gap o)
    ((ν).pos_iff.mpr (mul_ne_zero h.valid.scale.nonzero second_param_nz))

#print axioms DispRed.sees
#print axioms depth_label
#print axioms DepthCalibration.ratio
#print axioms DepthCalibration.label_gap
#print axioms DepthCalibration.unnormalized

end
end MultiplicationBudget.BReflection.Semilinear


namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare IsDedekindDomain
open MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 22000
set_option synthInstance.maxHeartbeats 180000

local instance insidePeakEightDepthActual1 : Algebra PencilField PencilSource := pencilAlgebra familyTwo familyTwo_injective
local instance insidePeakEightDepthActual2 : Algebra PencilBase PencilSource := pencilBaseAlgebra familyTwo familyTwo_injective
local instance insidePeakEightDepthActual3 : IsScalarTower PencilBase PencilField PencilSource := pencilTower familyTwo familyTwo_injective
local instance insidePeakEightDepthActual4 : Module.Finite PencilField PencilSource := actualPencilFinite familyTwo familyTwo_injective
local instance insidePeakEightDepthActual5 : Algebra.IsSeparable PencilField PencilSource := inferInstance
local instance insidePeakEightDepthActual6 : Module.IsTorsionFree PencilBase PencilSource :=
  .trans_faithfulSMul PencilBase PencilField PencilSource
local notation "C₂" => SecondOriginalIntegral
local instance insidePeakEightDepthActual7 : IsDedekindDomain C₂ :=
  IsIntegralClosure.isDedekindDomain PencilBase PencilField PencilSource C₂
local instance insidePeakEightDepthActual8 : IsFractionRing C₂ PencilSource :=
  integralClosure.isFractionRing_of_finite_extension PencilField PencilSource


open MultiplicationBudget.PencilTwist
open MultiplicationBudget.PencilTwist.Terminal SecondPole
local instance insidePeakEightDepthActual9 (R : Type) [CommRing R] [Algebra ℚ R] : Algebra ℚ (DualNumber R) := secondDualRatAlgebra R

open MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Label
open SecondPole.DeepOctic
local notation "Z" => secondOriginalEvenRow
local notation "Y₀" => secondOriginalOddRow
local notation "A₀" => actualSecondShiftedA
local notation "B₀" => secondFiniteShiftedB
local notation "U₀" => (A₀/trueParam)
local notation "μ" => secondOriginalEvenRow.d⁻¹

open IsLocalRing SecondWide
variable {q : SecondActualPrime} {d : OcticFrame q}
local notation "ν" => secondV q
local notation "ι" => primeToField (secondIdeal q)
local notation "ρ" => residue (secondDVR q)
local notation "H₀" => secondFiniteActualH.snd


def secondDepthInput : DeepOctic.Input PencilSource where
  z := secondUpperRaw
  Y := preY
  T := preT
  V := preV
  W := preW
  P := preP
  L := preL
  O := preO
  «Z» := secondDeepSlots
  H := H₀
  j := secondFiniteActualH1.snd
  k := secondFiniteActualH0.snd
  x := (Z).x
  u := (Z).u
  s := (Z).s
  r := (Y₀).r
  «μ» := (Z).d⁻¹
  h := (Z).d^2/(Z).t
  δ := (Z).t^2/((Z).d*(Z).c)

theorem DepthCalibration.source (h : DepthCalibration d)
    (hc : ν (Z).t^2<ν (Z).d*ν (Z).c) :
    DeepOctic.Source secondDepthInput := by
  have nd := (OcticScale.pole h.valid.scale.peak).1
  have tn := second_octic_quartic_ne
  have cn : (Z).c≠0 := by
    intro u
    rw [u,map_zero,mul_zero] at hc
    exact (not_lt_of_ge zero_le) hc
  obtain ⟨j,k,_⟩ := second_deep_heads
  refine ⟨h.nzA,h.nzB,h.valid.scale.nonzero,div_ne_zero (pow_ne_zero 2 nd) tn,
    div_ne_zero (pow_ne_zero 2 tn) (mul_ne_zero nd cn),second_upper_source,second_upper_eta,
    k,j,secondFiniteActual_high_zero,second_upper_original,second_octic_mixed.2.2,?_⟩
  have t : secondDepthInput.h⁻¹*secondDepthInput.tc=(Z).t := by
    change ((Z).d^2/(Z).t)⁻¹*(μ^2)⁻¹=(Z).t
    field_simp
  have c : (secondDepthInput.δ*secondDepthInput.h^2)⁻¹*secondDepthInput.cc=(Z).c := by
    change ((Z).t^2/((Z).d*(Z).c)*((Z).d^2/(Z).t)^2)⁻¹*(μ^3)⁻¹=(Z).c
    field_simp
  rw [t,c]
  exact second_octic_lower

theorem DepthCalibration.gap (h : DepthCalibration d)
    (o : Odd (secondInertia q)) :
    Gap ν secondDepthInput.chart := by
  have n := mul_ne_zero h.nzA h.nzB
  have y := h.unnormalized o
  have e := div_lt_div_of_pos_right y ((ν).pos_iff.mpr n)
  rw [←map_div₀,←map_div₀] at e
  change ν (μ^2*secondFiniteActualH0.snd/(A₀*B₀)-2*(μ*secondFiniteActualH1.snd/(A₀*B₀))-
    H₀/(A₀*B₀)-2*(μ*(Z).f/A₀)*(μ*(Y₀).g/B₀)/3)<
    ν (μ*secondFiniteActualH1.snd/(A₀*B₀)+H₀/(A₀*B₀))
  convert e using 2 <;> (field_simp [h.nzA,h.nzB];ring)

#print axioms secondDepthInput
#print axioms DepthCalibration.source
#print axioms DepthCalibration.gap

end
end MultiplicationBudget.BReflection.Semilinear
