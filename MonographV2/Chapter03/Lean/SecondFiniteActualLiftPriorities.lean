import SecondFiniteActualDirectionResiduePivots
import SecondFiniteActualLostLabels
import SecondFiniteLostProjectionCoordinates
import SecondFiniteSwapConsumer
namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare
  MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB IsDedekindDomain
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 150000
local instance : Algebra PencilField PencilSource := pencilAlgebra familyTwo familyTwo_injective
local instance : Algebra PencilBase PencilSource := pencilBaseAlgebra familyTwo familyTwo_injective
local instance : IsScalarTower PencilBase PencilField PencilSource := pencilTower familyTwo familyTwo_injective
local instance : Module.Finite PencilField PencilSource := actualPencilFinite familyTwo familyTwo_injective
local instance : Algebra.IsSeparable PencilField PencilSource := inferInstance
local instance : Module.IsTorsionFree PencilBase PencilSource := .trans_faithfulSMul PencilBase PencilField PencilSource
local notation "C₂" => SecondOriginalIntegral
local instance : IsDedekindDomain C₂ := IsIntegralClosure.isDedekindDomain PencilBase PencilField PencilSource C₂
local instance : IsFractionRing C₂ PencilSource := integralClosure.isFractionRing_of_finite_extension PencilField PencilSource
local instance (T:Type) [CommRing T] [Algebra ℚ T]:Algebra ℚ (DualNumber T):=secondDualRatAlgebra T

theorem secondFinite_actual_lift_priorities (q:SecondActualPrime) (A B:PencilSource)
    (hA0:A≠0) (hB0:B≠0)
    (hLam:(actualSecondHeightOne q).valuation PencilSource trueParam≤(actualSecondHeightOne q).valuation PencilSource A)
    (hB:1≤(actualSecondHeightOne q).valuation PencilSource B)
    (keepA keepB:Bool)
    (hAc:if keepA then A=trueParam else (actualSecondHeightOne q).valuation PencilSource trueParam<(actualSecondHeightOne q).valuation PencilSource A)
    (hBc:if keepB then B=1 else 1<(actualSecondHeightOne q).valuation PencilSource B)
    (hAp:keepA=false→A=actualSecondShiftedA∨
      (A=secondOriginalEvenRow.f ∧ (actualSecondHeightOne q).valuation PencilSource actualSecondShiftedA<(actualSecondHeightOne q).valuation PencilSource A)∨
      (A=secondOriginalEvenRow.s ∧ (actualSecondHeightOne q).valuation PencilSource actualSecondShiftedA<(actualSecondHeightOne q).valuation PencilSource A ∧
      (actualSecondHeightOne q).valuation PencilSource secondOriginalEvenRow.f<(actualSecondHeightOne q).valuation PencilSource A))
    (hBp:keepB=false→B=secondFiniteShiftedB∨
      (B=secondOriginalOddRow.g ∧ (actualSecondHeightOne q).valuation PencilSource secondFiniteShiftedB<(actualSecondHeightOne q).valuation PencilSource B)∨
      (B=secondOriginalOddRow.r ∧ (actualSecondHeightOne q).valuation PencilSource secondFiniteShiftedB<(actualSecondHeightOne q).valuation PencilSource B ∧
      (actualSecondHeightOne q).valuation PencilSource secondOriginalOddRow.g<(actualSecondHeightOne q).valuation PencilSource B))
    (y:Fin 31→SecondFiniteInteger q) (u:Fin 10→SecondFiniteInteger q)
    (hy:∀ j:Fin 31,finiteDualScaleMap (eval₂RingHom (SecondFiniteInteger q).toSubring.subtype A) B
      (finiteScaleMonomial j.val (y j))=secondDualTargetLabels secondOriginalTargetLabels j)
    (hu:∀ j:Fin 10,finiteDualScaleMap (eval₂RingHom (SecondFiniteInteger q).toSubring.subtype A) B
        (finiteScaleMonomial (finiteLowFieldColor j) (u j))=finiteLowFieldValues secondOriginalDualRow
          (secondOriginalDualRow.x*hOf secondOriginalDualTarget (sectionT secondOriginalDualTarget {secondOriginalDualRow with x:=0})) j):
    let I:=SecondFiniteInteger q
    let E:=SecondFiniteResidue q
    letI : Algebra ℚ E:=((secondFiniteResidueConstants q).comp (algebraMap ℚ (L 31))).toAlgebra
    let ρ:=IsLocalRing.residue I
    ∀ xp up:E,
      let z:=secondChartLift keepA keepB (secondFiniteResidueConstants q∘vars 31) (ρ∘u) xp up
      (keepA=false→secondFiniteLostPriority z) ∧
      (keepB=false→secondFiniteLostPriority (secondFiniteSwap z)):=by
  dsimp only
  let V:=(actualSecondHeightOne q).valuation PencilSource
  let I:=SecondFiniteInteger q
  let E:=SecondFiniteResidue q
  let _ : Algebra ℚ I:=((secondFiniteIntegralConstants q).comp (algebraMap ℚ (L 31))).toAlgebra
  let _ : Algebra ℚ E:=((secondFiniteResidueConstants q).comp (algebraMap ℚ (L 31))).toAlgebra
  let ρ:=IsLocalRing.residue I
  let full:=secondFiniteResidueConstants q∘vars 31
  let α:I:=u 0-algebraMap ℚ I (3/8)*y 30
  let β:I:=u 1-algebraMap ℚ I (3/8)*y 29
  have hc:=secondFinite_actual_chart_coordinates q A B hA0 hB0 y u hy hu
  change (α:PencilSource)=actualSecondShiftedA/A ∧ (β:PencilSource)=secondFiniteShiftedB/B ∧ _ at hc
  obtain ⟨hf,hg⟩:=secondFinite_actual_fg_coordinates q A B hA0 hB0 u hu
  obtain ⟨hs,hr⟩:=secondFinite_actual_sr_coordinates q A B hA0 hB0 u hu
  have hm:=secondFinite_actual_masked_labels q A B hA0 hB0 hLam hB keepA keepB hAc hBc y hy
  change ρ∘y=secondLabelMask keepA keepB full at hm
  have hzero (w:I) (x S:PencilSource) (hS:S≠0) (hw:(w:PencilSource)=x/S) (hv:V x<V S):ρ w=0:=by
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    apply (V.mem_maximalIdeal_iff).2
    change V (w:PencilSource)<1
    rw [hw,map_div₀]
    exact (div_lt_one₀ (pos_iff_ne_zero.mpr ((_root_.map_ne_zero V).2 hS))).mpr hv
  have hone (w:I) (x S:PencilSource) (hS:S≠0) (hw:(w:PencilSource)=x/S) (he:x=S):ρ w=1:=by
    have h:w=1:=Subtype.ext (by rw [hw,he,div_self hS];rfl)
    rw [h,map_one]
  intro xp up
  let z:=secondChartLift keepA keepB full (ρ∘u) xp up
  obtain ⟨za,zb,zf,zg,_,_,zs,zr,_⟩:=secondChartLift_coordinates keepA keepB full (ρ∘u) xp up
  have h30:=congrFun hm 30
  have h29:=congrFun hm 29
  change ρ (y 30)=secondLabelMask keepA keepB full 30 at h30
  change ρ (y 29)=secondLabelMask keepA keepB full 29 at h29
  have za':z 0=ρ α:=by
    change z 0=ρ (u 0-algebraMap ℚ I (3/8)*y 30)
    unfold z
    rw [za,←h30,map_sub,map_mul,map_algebra_rat];rfl
  have zb':z 1=ρ β:=by
    change z 1=ρ (u 1-algebraMap ℚ I (3/8)*y 29)
    unfold z
    rw [zb,←h29,map_sub,map_mul,map_algebra_rat];rfl
  constructor
  · intro h
    unfold secondFiniteLostPriority
    rcases hAp h with h|⟨h,ha⟩|⟨h,ha,hf'⟩
    · left;exact za'.trans (hone α _ _ hA0 hc.1 h.symm)
    · right;left
      exact ⟨za'.trans (hzero α _ _ hA0 hc.1 ha),zf.trans (hone _ _ _ hA0 hf h.symm)⟩
    · right;right
      exact ⟨za'.trans (hzero α _ _ hA0 hc.1 ha),zf.trans (hzero _ _ _ hA0 hf hf'),zs.trans (hone _ _ _ hA0 hs h.symm)⟩
  · intro h
    change z 1=1∨(z 1=0∧z 3=1)∨(z 1=0∧z 3=0∧z 9=1)
    rcases hBp h with h|⟨h,hb⟩|⟨h,hb,hg'⟩
    · left;rw [zb'];exact hone β _ _ hB0 hc.2.1 h.symm
    · right;left
      exact ⟨zb'.trans (hzero β _ _ hB0 hc.2.1 hb),zg.trans (hone _ _ _ hB0 hg h.symm)⟩
    · right;right
      exact ⟨zb'.trans (hzero β _ _ hB0 hc.2.1 hb),zg.trans (hzero _ _ _ hB0 hg hg'),zr.trans (hone _ _ _ hB0 hr h.symm)⟩

#print axioms secondFinite_actual_lift_priorities
end
end MultiplicationBudget.BReflection.Semilinear
