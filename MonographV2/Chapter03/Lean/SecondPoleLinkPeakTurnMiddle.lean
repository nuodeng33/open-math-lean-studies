import SecondPoleLinkPeakEightTurnBalance
import SecondPoleLinkPeakTurnStart

namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare IsDedekindDomain
open MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 22000
set_option synthInstance.maxHeartbeats 180000

local instance insidePeakEightTurnModels1 : Algebra PencilField PencilSource := pencilAlgebra familyTwo familyTwo_injective
local instance insidePeakEightTurnModels2 : Algebra PencilBase PencilSource := pencilBaseAlgebra familyTwo familyTwo_injective
local instance insidePeakEightTurnModels3 : IsScalarTower PencilBase PencilField PencilSource := pencilTower familyTwo familyTwo_injective
local instance insidePeakEightTurnModels4 : Module.Finite PencilField PencilSource := actualPencilFinite familyTwo familyTwo_injective
local instance insidePeakEightTurnModels5 : Algebra.IsSeparable PencilField PencilSource := inferInstance
local instance insidePeakEightTurnModels6 : Module.IsTorsionFree PencilBase PencilSource :=
  .trans_faithfulSMul PencilBase PencilField PencilSource
local notation "C₂" => SecondOriginalIntegral
local instance insidePeakEightTurnModels7 : IsDedekindDomain C₂ :=
  IsIntegralClosure.isDedekindDomain PencilBase PencilField PencilSource C₂
local instance insidePeakEightTurnModels8 : IsFractionRing C₂ PencilSource :=
  integralClosure.isFractionRing_of_finite_extension PencilField PencilSource


open MultiplicationBudget.PencilTwist
open MultiplicationBudget.PencilTwist.Terminal SecondPole
local instance insidePeakEightTurnModels9 (R : Type) [CommRing R] [Algebra ℚ R] : Algebra ℚ (DualNumber R) := secondDualRatAlgebra R

open IsLocalRing SecondWide
variable {q : SecondActualPrime} {d : OcticFrame q}
local notation "Z" => secondOriginalEvenRow
local notation "Y₀" => secondOriginalOddRow
local notation "ι" => primeToField (secondIdeal q)
local notation "ρ" => residue (secondDVR q)
local notation "ν" => secondV q


open SecondPole.Sector SecondPole.Sector.Turn
local notation "μ" => secondOriginalEvenRow.c/secondOriginalEvenRow.t^2
local notation "X₀" => μ*secondOriginalEvenRow.x
local notation "U₀" => μ^2*secondOriginalEvenRow.u
local notation "H₀" => secondFiniteActualH.snd
local notation "A₀" => actualSecondShiftedA
local notation "B₀" => secondFiniteShiftedB
variable {t c D : secondDVR q}

variable {j : Bool} {τ : PencilSource}
local notation "p₀" => orient j (d.point t c D)
variable (k : TurnChart d t c D)
    (z : Start (secondV q) (primeToField (secondIdeal q)) j (orient j (d.point t c D)) d.A X₀ U₀)
    (r : Turn.Range (secondV q) (primeToField (secondIdeal q)) (orient j (d.point t c D)) d.A X₀ U₀ τ)
include k z r


theorem TurnChart.models :
    let Y := secondOriginalDualTarget
    let T := sectionT Y secondOriginalDualRow
    let V := vOf Y T
    let Q := Y/ₘT
    let M := wbar V (wOf Y T)
    let I := max (ν d.A) (ν trueParam)
    let J := max 1 (ν d.B)
    Models ν secondDepthInput d.A d.B μ (Z).t (Z).c τ (speed (ν μ) (ν d.A)) I J
      (Window.read Q) (Window.read (shiftH0 Q V)) (Window.read (shiftH1 Q V M))
        (Window.read (shiftH2 Q V M)) := by
  let h := k.valid
  have ha : ν (ι (d.a 0))≤ν τ := by
    cases j
    · exact r.a
    exact r.b
  have hb : ν (ι (d.b 0))≤ν τ := by
    cases j
    · exact r.b
    exact r.a
  have hd : ν (ι D)≤ν τ := by cases j <;> exact r.d
  have ed : ν (μ*(Z).d)≤ν τ := by rwa [←k.hd]
  have small : speed (ν μ) (ν d.A)<ν τ := by
    rw [speed,max_eq_left (mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le z.scale.le))]
    exact k.leading.trans_le hd
  rw [show ι (d.a 0)=A₀/d.A from h.upper 0,map_div₀,
    div_le_iff₀ ((ν).pos_iff.mpr h.na)] at ha
  rw [show ι (d.b 0)=B₀/d.B from h.lower 0,map_div₀,
    div_le_iff₀ ((ν).pos_iff.mpr h.nb)] at hb
  have box := h.radius t c k.ht k.hc
  obtain ⟨band,l,tail⟩ := h.low box.t box.c
  obtain ⟨chain,_,top⟩ := second_octic_mixed
  obtain ⟨ab,labels⟩ := h.data
  exact ⟨h.na,h.nb,h.scale.nonzero,r.nz,r.small,z.scale.le,small,le_max_left _ _,le_max_right _ _,
    ab,ha,hb,ed,r.x,r.u,k.fixed.le,k.jsmall,second_upper_source,second_upper_original,
    secondFiniteActual_high_zero,second_wide_constant,top,second_octic_lower,tail,l,chain,labels,
    band,box⟩

omit z in
theorem TurnChart.common : Force.Common ν (μ/τ) secondUpperRaw := by
  have hd : ν (ι D)≤ν τ := by cases j <;> exact r.d
  refine ⟨fun n e=>secondAdic_nat_unit q n e,fun i=>(secondAdic_trueLabels_unit q i).le,?_,?_,
    secondAdic_trueParam_small q⟩
  · rw [map_div₀,div_lt_one₀ ((ν).pos_iff.mpr r.nz)]
    exact k.leading.trans_le hd
  change ν (μ/τ*(Z).d)≤1
  rw [div_mul_eq_mul_div,←k.hd,map_div₀,div_le_one₀ ((ν).pos_iff.mpr r.nz)]
  exact hd

omit z in
theorem TurnChart.increase : ν μ<ν (μ/τ) := by
  rw [map_div₀ (ν) μ τ,lt_div_iff₀ ((ν).pos_iff.mpr r.nz)]
  exact mul_lt_of_lt_one_right ((ν).pos_iff.mpr k.valid.scale.nonzero) r.small

#print axioms TurnChart.models
#print axioms TurnChart.common
#print axioms TurnChart.increase

end
end MultiplicationBudget.BReflection.Semilinear


namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare IsDedekindDomain
open MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 22000
set_option synthInstance.maxHeartbeats 180000

local instance insidePeakEightTurnActual1 : Algebra PencilField PencilSource := pencilAlgebra familyTwo familyTwo_injective
local instance insidePeakEightTurnActual2 : Algebra PencilBase PencilSource := pencilBaseAlgebra familyTwo familyTwo_injective
local instance insidePeakEightTurnActual3 : IsScalarTower PencilBase PencilField PencilSource := pencilTower familyTwo familyTwo_injective
local instance insidePeakEightTurnActual4 : Module.Finite PencilField PencilSource := actualPencilFinite familyTwo familyTwo_injective
local instance insidePeakEightTurnActual5 : Algebra.IsSeparable PencilField PencilSource := inferInstance
local instance insidePeakEightTurnActual6 : Module.IsTorsionFree PencilBase PencilSource :=
  .trans_faithfulSMul PencilBase PencilField PencilSource
local notation "C₂" => SecondOriginalIntegral
local instance insidePeakEightTurnActual7 : IsDedekindDomain C₂ :=
  IsIntegralClosure.isDedekindDomain PencilBase PencilField PencilSource C₂
local instance insidePeakEightTurnActual8 : IsFractionRing C₂ PencilSource :=
  integralClosure.isFractionRing_of_finite_extension PencilField PencilSource


open MultiplicationBudget.PencilTwist
open MultiplicationBudget.PencilTwist.Terminal SecondPole
local instance insidePeakEightTurnActual9 (R : Type) [CommRing R] [Algebra ℚ R] : Algebra ℚ (DualNumber R) := secondDualRatAlgebra R

open IsLocalRing SecondWide
variable {q : SecondActualPrime} {d : OcticFrame q}
local notation "Z" => secondOriginalEvenRow
local notation "Y₀" => secondOriginalOddRow
local notation "ι" => primeToField (secondIdeal q)
local notation "ρ" => residue (secondDVR q)
local notation "ν" => secondV q


open SecondPole.Sector SecondPole.Sector.Turn
local notation "μ" => secondOriginalEvenRow.c/secondOriginalEvenRow.t^2
local notation "X₀" => μ*secondOriginalEvenRow.x
local notation "U₀" => μ^2*secondOriginalEvenRow.u
local notation "H₀" => secondFiniteActualH.snd
local notation "A₀" => actualSecondShiftedA
local notation "B₀" => secondFiniteShiftedB
variable {t c D : secondDVR q}

variable {j : Bool} {τ : PencilSource}
local notation "p₀" => orient j (d.point t c D)
variable (k : TurnChart d t c D)
    (z : Start (secondV q) (primeToField (secondIdeal q)) j (orient j (d.point t c D)) d.A X₀ U₀)
    (r : Turn.Range (secondV q) (primeToField (secondIdeal q)) (orient j (d.point t c D)) d.A X₀ U₀ τ)
include k z r


theorem TurnChart.errors :
    Errors ν (ν τ) j (Point.map ι (orient j p₀)) X₀ U₀ := by
  have h := k.valid
  have cut := k.models z r
  have base := k.common r
  have inc := k.increase r
  rw [orient_twice,h.point t c D k.ht k.hc k.hd]
  have bound : ν (valueM2 (sample secondUpperRaw μ (Z).t (Z).c (Z).s (Y₀).r d.A d.B))≤1 := by
    rw [←h.point t c D k.ht k.hc k.hd,←mapM2]
    exact (second_scalar_local_iff q _).mp ⟨_,rfl⟩
  cases j
  · have ul : ν μ*ν trueParam=ν d.A := h.label.mp z.q
    refine cut.direct bound ⟨base,(ν).pos_iff.mpr second_param_nz,?_,?_⟩ ul
    · change ν A₀<ν (μ/τ)*ν trueParam
      exact (h.boundA 0).trans_lt (ul.symm.trans_lt
        (mul_lt_mul_of_pos_right inc ((ν).pos_iff.mpr second_param_nz)))
    have f : ν (ι (d.a 1))<1 := z.f
    rw [show ι (d.a 1)=μ*(Z).f/d.A from h.upper 1,map_div₀,
      div_lt_one₀ ((ν).pos_iff.mpr h.na),map_mul,←ul] at f
    exact (mul_lt_mul_iff_right₀ ((ν).pos_iff.mpr h.scale.nonzero)).mp f
  have ur : ν μ=ν d.B := h.linear.mp z.q
  refine cut.exchanged bound ⟨base,?_,?_,?_,?_⟩ ur
  · exact (h.boundA 0).trans_lt z.scale
  · exact (h.boundB 0).trans_lt (ur.symm.trans_lt inc)
  · change ν (μ/τ*(Z).f)≤1
    rw [div_mul_eq_mul_div,map_div₀,div_le_one₀ ((ν).pos_iff.mpr r.nz)]
    exact (h.boundA 1).trans r.scale
  have g : ν (ι (d.b 1))<1 := z.f
  rw [show ι (d.b 1)=μ*(Y₀).g/d.B from h.lower 1,map_div₀,div_lt_one₀ ((ν).pos_iff.mpr h.nb),
    map_mul,←ur] at g
  exact (mul_lt_mul_iff_right₀ ((ν).pos_iff.mpr h.scale.nonzero)).mp (g.trans_eq (mul_one _).symm)

#print axioms TurnChart.errors
omit k z r

theorem second_no_middle_point (hq : secondGood q) : ¬secondMiddlePoint q := by
  intro h
  obtain ⟨k,t₀,c₀,D₀,a⟩ := turn_chart_exists h
  obtain ⟨j,z⟩ := a.start
  have hi := primeToField_injective (secondIdeal q)
  have hv := second_scalar_local_iff q
  obtain ⟨eq,n⟩ := z.balance hi hv (fun _ u=>a.errors z u)
  subst j
  change ν k.A=ν (ι D₀) at n
  rw [a.hd,map_mul] at n
  have g : ρ (k.a 1)≠0 := z.g
  have u := (residue_unit ν ι hi hv _).mp g
  rw [show ι (k.a 1)=μ*(Z).f/k.A from a.valid.upper 1,map_div₀,
    div_eq_one_iff_eq ((ν).pos_iff.mpr a.valid.na).ne',map_mul,n] at u
  have same : ν (Z).f=ν (Z).d := mul_left_cancel₀ ((ν).pos_iff.mpr a.valid.scale.nonzero).ne' u
  have unit : ν ((Z).f/(Z).d)=1 := by
    rw [map_div₀,same,div_self (zero_lt_one.trans a.valid.scale.peak.1).ne']
  have sign : fractionSign P31 ((Z).f/(Z).d)= -((Z).f/(Z).d) := by
    rw [map_div₀,second_rate_sign.2.2,second_octic_invariant,neg_div]
  exact (second_integral_odd_small q hq _ sign unit.le).ne unit

#print axioms second_no_middle_point

end
end MultiplicationBudget.BReflection.Semilinear
