import SecondFiniteMixedJetCoordinate
import SecondFiniteHighTriple
import SecondFiniteActualLowProjection
import SecondOriginalHConstant

namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare
  MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB IsDedekindDomain
noncomputable section
set_option maxHeartbeats 1200000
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

/-- Exact original three high readouts, in the actual physical field. Forgetting
x,u in the section does not change this undisplaced high triple. -/
theorem secondFinite_physical_high_triple (i:Fin 3):
    finiteHighTriple secondOriginalDualTarget {secondOriginalDualRow with x:=0,u:=0} i=
      (![secondFiniteActualH0,secondFiniteActualH1,secondFiniteActualH] :Fin 3→DualNumber PencilSource) i:=by
  fin_cases i
  · rfl
  · rfl
  · let z:RowInput (DualNumber PencilSource):={secondOriginalDualRow with x:=0,u:=0}
    have hy:Centered secondOriginalDualTarget 32:=by rw [←secondOriginalDual_target_eq];exact AffineB.F_top _
    have H:=(actual_second_H_constant hy z).2.2.2.2
    exact H

/-- The *same* 31 target and ten source lifts used in the genuine finite
low projection also give each high readout as its normalized physical
mixed scalar in the actual residue field. No independent chart label or
new valuation hypothesis is introduced. -/
theorem secondFinite_actual_high_projection (q:SecondActualPrime) (A B:PencilSource)
    (hA0:A≠0) (hB0:B≠0)
    (hA:(actualSecondHeightOne q).valuation PencilSource A<1)
    (y:Fin 31→SecondFiniteInteger q) (u:Fin 10→SecondFiniteInteger q)
    (hy:∀ j:Fin 31,finiteDualScaleMap (eval₂RingHom (SecondFiniteInteger q).toSubring.subtype A) B
      (finiteScaleMonomial j.val (y j))=secondDualTargetLabels secondOriginalTargetLabels j)
    (hu:∀ j:Fin 10,finiteDualScaleMap (eval₂RingHom (SecondFiniteInteger q).toSubring.subtype A) B
        (finiteScaleMonomial (finiteLowFieldColor j) (u j))=finiteLowFieldValues secondOriginalDualRow
          (secondOriginalDualRow.x*hOf secondOriginalDualTarget (sectionT secondOriginalDualTarget {secondOriginalDualRow with x:=0})) j)
    (i:Fin 3):
    let I:=SecondFiniteInteger q
    let E:=SecondFiniteResidue q
    letI : Algebra ℚ E:=((secondFiniteResidueConstants q).comp (algebraMap ℚ (L 31))).toAlgebra
    let ρ:=IsLocalRing.residue I
    ∃ v:I,(v:PencilSource)=((![secondFiniteActualH0,secondFiniteActualH1,secondFiniteActualH] :Fin 3→DualNumber PencilSource) i).snd/(A*B) ∧
      ρ v=finiteScalePick 3 (finiteHighTriple (NormalB.target (fun j=>finiteJetMonomial j.val (ρ (y j)))) (finiteLowRowJet (ρ∘u)) i):=by
  dsimp only
  let V:=(actualSecondHeightOne q).valuation PencilSource
  let I:=SecondFiniteInteger q
  let E:=SecondFiniteResidue q
  let _ : Algebra ℚ I:=((secondFiniteIntegralConstants q).comp (algebraMap ℚ (L 31))).toAlgebra
  let _ : Algebra ℚ E:=((secondFiniteResidueConstants q).comp (algebraMap ℚ (L 31))).toAlgebra
  let ι:I→+*PencilSource:=I.toSubring.subtype
  let aI:I:=⟨A,hA.le⟩
  let ρ:=IsLocalRing.residue I
  let φ:=finiteDualScaleMap (eval₂RingHom ι A) B
  let ψ:=finiteDualScaleMap (finiteScaleJet ρ) 1
  let Ylift:=NormalB.target (fun j=>finiteScaleMonomial j.val (y j))
  let wlift:=finiteLowRowMonomial u
  let Y:=secondOriginalDualTarget
  let w:=secondOriginalDualRow
  let e:=w.x*hOf Y (sectionT Y {w with x:=0})
  have haI:aI≠0:=by intro h;apply hA0;exact congrArg Subtype.val h
  have hρ:ρ aI=0:=Ideal.Quotient.eq_zero_iff_mem.mpr ((V.mem_maximalIdeal_iff).2 hA)
  have hYM:Ylift.map φ=Y:=by
    unfold Ylift Y secondOriginalDualTarget
    rw [NormalB.target_map]
    congr 1
    exact funext hy
  have hwM:mapRowInput φ wlift={w with x:=0,u:=0}:=finiteLowRow_actual_map φ w e u hu
  have hylc:Centered Ylift 32:=NormalB.target_top _
  let g:=finiteScaleGrade (D:=I)
  have hrat (r:ℚ):g.pure 0 (algebraMap ℚ (DualNumber I[X]) r):=by
    change (0:I[X])=0 ∧ True
    exact ⟨rfl,trivial⟩
  have hgood:g.pure 3 (finiteHighTriple Ylift wlift i):=
    finiteHighTriple_good g hrat hylc (finiteScaleTarget_good y) wlift
      (finiteScaleMonomial_good 10 (u 0)) (finiteScaleMonomial_good 9 (u 1))
      (finiteScaleMonomial_good 8 (u 2)) (finiteScaleMonomial_good 6 (u 3))
      (finiteScaleMonomial_good 5 (u 4)) i
  obtain ⟨v,hv,hres⟩:=finiteScaleJet_mixed_coordinate ι (Subring.subtype_injective _) ρ aI haI hρ B hB0
    (finiteHighTriple Ylift wlift i) hgood
  have hv':ι v=(φ (finiteHighTriple Ylift wlift i)).snd/(A*B):=hv
  rw [finiteHighTriple_map φ hylc,hYM,hwM,secondFinite_physical_high_triple i] at hv'
  have hr':ρ v=finiteScalePick 3 (ψ (finiteHighTriple Ylift wlift i)):=hres
  have hmap:=finiteHighTriple_map (R:=DualNumber I[X]) (S:=DualNumber (DualNumber E)) ψ hylc wlift i
  rw [hmap,
    show Ylift.map ψ=NormalB.target (fun l=>finiteJetMonomial l.val (ρ (y l))) from finiteScaleTarget_jet ρ y,
    show mapRowInput ψ wlift=finiteLowRowJet (ρ∘u) from finiteLowRow_jet ρ u] at hr'
  exact ⟨v,hv',hr'⟩

#print axioms secondFinite_physical_high_triple
#print axioms secondFinite_actual_high_projection
end
end MultiplicationBudget.BReflection.Semilinear
