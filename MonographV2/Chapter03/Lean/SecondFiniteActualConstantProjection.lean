import SecondFiniteActualLowInputs
import SecondFiniteActualEtaAll
import SecondFiniteActualConstantScalar
import SecondFiniteProjectedData
import SecondFiniteConstantProjection
import SecondFiniteOriginalResidueLabels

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

/-! The genuine original c-pole q with all seven exact low slope residue equations. -/
theorem secondFinite_actual_constant_low_projection (q:SecondActualPrime) (A B:PencilSource)
    (hA0:A≠0) (hB0:B≠0)
    (hA:(actualSecondHeightOne q).valuation PencilSource A<1)
    (hLam:(actualSecondHeightOne q).valuation PencilSource trueParam≤
      (actualSecondHeightOne q).valuation PencilSource A)
    (hB:1≤(actualSecondHeightOne q).valuation PencilSource B)
    (ha:(actualSecondHeightOne q).valuation PencilSource secondOriginalEvenRow.a≤
      (actualSecondHeightOne q).valuation PencilSource A)
    (hb:(actualSecondHeightOne q).valuation PencilSource secondOriginalOddRow.b≤
      (actualSecondHeightOne q).valuation PencilSource B)
    (hd:(actualSecondHeightOne q).valuation PencilSource secondOriginalEvenRow.d≤1)
    (hf:(actualSecondHeightOne q).valuation PencilSource secondOriginalEvenRow.f≤
      (actualSecondHeightOne q).valuation PencilSource A)
    (hg:(actualSecondHeightOne q).valuation PencilSource secondOriginalOddRow.g≤
      (actualSecondHeightOne q).valuation PencilSource B)
    (hs:(actualSecondHeightOne q).valuation PencilSource secondOriginalEvenRow.s≤
      (actualSecondHeightOne q).valuation PencilSource A)
    (hr:(actualSecondHeightOne q).valuation PencilSource secondOriginalOddRow.r≤
      (actualSecondHeightOne q).valuation PencilSource B)
    (ht:(actualSecondHeightOne q).valuation PencilSource secondOriginalEvenRow.t≤1)
    (hc:1<(actualSecondHeightOne q).valuation PencilSource secondOriginalEvenRow.c):
    let I:=SecondFiniteInteger q
    let E:=SecondFiniteResidue q
    letI : Algebra ℚ I:=((secondFiniteIntegralConstants q).comp (algebraMap ℚ (L 31))).toAlgebra
    letI : Algebra ℚ E:=((secondFiniteResidueConstants q).comp (algebraMap ℚ (L 31))).toAlgebra
    let φ:=finiteDualScaleMap (eval₂RingHom I.toSubring.subtype A) B
    let ρ:=IsLocalRing.residue I
    let e:=secondOriginalDualRow.x*hOf secondOriginalDualTarget
      (sectionT secondOriginalDualTarget {secondOriginalDualRow with x:=0})
    ∃ y:Fin 31→I, ∃ u:Fin 10→I,
      (∀ j:Fin 31,φ (finiteScaleMonomial j.val (y j))=secondDualTargetLabels secondOriginalTargetLabels j) ∧
      (∀ j:Fin 10,φ (finiteScaleMonomial (finiteLowFieldColor j) (u j))=finiteLowFieldValues {secondOriginalDualRow with c:=0} e j) ∧
      ∀ k:Fin 7,finiteScalePick (finiteLowDegree k)
        ((finiteLowSlope (NormalB.target (fun j=>finiteJetMonomial j.val (ρ (y j))))
          (finiteLowRowJet (ρ∘u)) (finiteJetMonomial 3 (ρ (u 9)))).coeff (finiteLowDegree k))=0:=by
  dsimp only
  classical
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
  let Y:=secondOriginalDualTarget
  let wAct:=secondOriginalDualRow
  let w:RowInput (DualNumber PencilSource):={wAct with c:=0}
  let e:=w.x*hOf Y (sectionT Y {w with x:=0})
  have haI:aI≠0:=by intro H;apply hA0;exact congrArg Subtype.val H
  have hρ:ρ aI=0:=by
    have hm:aI∈IsLocalRing.maximalIdeal I:=(V.mem_maximalIdeal_iff).2 hA
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hm
  have hη:=secondFinite_actual_eta_bound q A B hA0 hB0 hA.le hLam hB ha hb hd hf hg
  have hc0:V (0:PencilSource)≤1:=by rw [map_zero];exact zero_le
  have hinputs:=secondFinite_actual_low_inputs q A B 0 hA.le hLam hB ha hb hd hf hg hs hr ht hc0 hη
  dsimp only at hinputs
  have hY:=secondFinite_target_grade q A B hA.le hLam hB
  have hylift (j:Fin 31):∃ y:I,φ (finiteScaleMonomial j.val y)=secondDualTargetLabels secondOriginalTargetLabels j:=by
    have hj:=hY j.val
    change finiteValColor V (V A) (V B) j.val (Y.coeff j.val) at hj
    have he:Y.coeff j.val=secondDualTargetLabels secondOriginalTargetLabels j:=by
      change secondOriginalDualTarget.coeff j.val=_
      simp only [secondOriginalDualTarget,NormalB.target,coeff_add,coeff_X_pow,NormalB.series_get,
        show ¬j.val=32 by omega,ite_false,zero_add]
    rw [he] at hj
    exact finiteScaleMonomial_lift V A B hA0 hB0 j.val _ hj
  have hulift (j:Fin 10):∃ u:I,φ (finiteScaleMonomial (finiteLowFieldColor j) u)=finiteLowFieldValues w e j:=by
    obtain ⟨H0,H1,H2,H3,H4,H5,H6,H7,H8,H9⟩:=hinputs
    have H:finiteValColor V (V A) (V B) (finiteLowFieldColor j) (finiteLowFieldValues w e j):=by
      fin_cases j
      · exact H0
      · exact H1
      · exact H2
      · exact H3
      · exact H4
      · exact H5
      · exact H6
      · exact H7
      · exact H8
      · exact H9
    exact finiteScaleMonomial_lift V A B hA0 hB0 _ _ H
  choose y hy using hylift
  choose u hu using hulift
  let Ylift:=NormalB.target (fun j=>finiteScaleMonomial j.val (y j))
  let wlift:=finiteLowRowMonomial u
  let elift:=finiteScaleMonomial 3 (u 9)
  have hYM:Ylift.map φ=Y:=by
    unfold Ylift Y secondOriginalDualTarget
    rw [NormalB.target_map]
    congr 1
    exact funext hy
  have hwM:mapRowInput φ wlift={w with x:=0,u:=0}:=finiteLowRow_actual_map φ w e u hu
  have heM:φ elift=e:=hu 9
  have hYc:Centered Y 32:=by rw [show Y=secondOriginalDualTarget from rfl,←secondOriginalDual_target_eq];exact AffineB.F_top _
  have hylc:Centered Ylift 32:=NormalB.target_top _
  have hygrade:(finiteScaleGrade (D:=I)).Good Ylift:=finiteScaleTarget_good y
  refine ⟨y,u,hy,hu,?_⟩
  intro k
  let j:=finiteLowDegree k
  have hj:4<j∨j=3:=by fin_cases k <;> decide
  have hzero:(secRsub Y wAct).coeff j=0:=by
    fin_cases k
    · exact congrFun secondOriginalDual_rows_zero (4:Fin 11)
    · exact congrFun secondOriginalDual_rows_zero (5:Fin 11)
    · exact congrFun secondOriginalDual_rows_zero (6:Fin 11)
    · exact congrFun secondOriginalDual_rows_zero (7:Fin 11)
    · exact congrFun secondOriginalDual_rows_zero (8:Fin 11)
    · exact congrFun secondOriginalDual_rows_zero (9:Fin 11)
    · exact congrFun secondOriginalDual_rows_zero (10:Fin 11)
  let c:=secondOriginalEvenRow.c
  have hcne:c≠0:=by intro H;change 1<V c at hc;rw [H,map_zero] at hc;exact (not_lt_of_ge zero_le) hc
  have hdlt:V c⁻¹<1:=by rw [map_inv₀];exact inv_lt_one_of_one_lt₀ hc
  let δI:I:=⟨c⁻¹,hdlt.le⟩
  have hdρ:ρ δI=0:=Ideal.Quotient.eq_zero_iff_mem.mpr ((V.mem_maximalIdeal_iff).2 hdlt)
  let δ:DualNumber PencilSource:=⟨c⁻¹,0⟩
  have hδ:δ*wAct.c=1:=by
    ext
    · change c⁻¹*c=1
      exact inv_mul_cancel₀ hcne
    · change c⁻¹*wAct.c.snd+0*wAct.c.fst=0
      rw [secondFinite_actual_c_snd_zero,mul_zero,zero_mul,add_zero]
  have hdφ:φ (finiteScaleMonomial 0 δI)=δ:=by
    ext
    · change (C δI).eval₂ ι A=c⁻¹
      rw [eval₂_C]
      rfl
    · change B*(0:I[X]).eval₂ ι A=0
      rw [eval₂_zero,mul_zero]
  have hphys:(finiteConstantProgram (Ylift.map φ) (mapRowInput φ wlift) (φ elift)
      (φ (finiteScaleMonomial 0 δI))).coeff j=0:=by
    rw [hYM,hwM,heM,hdφ]
    have heq:finiteConstantProgram Y {w with x:=0,u:=0} e δ=
        finiteConstantProgram Y wAct e δ:=rfl
    rw [heq]
    exact finiteConstantProgram_actual hYc wAct δ hδ j hj hzero
  have hpr:=finiteConstantProgram_projected_zero ι (Subring.subtype_injective _) ρ aI haI hρ B hB0
    hylc hygrade wlift elift
    (finiteScaleMonomial_good 10 (u 0)) (finiteScaleMonomial_good 9 (u 1))
    (finiteScaleMonomial_good 8 (u 2)) (finiteScaleMonomial_good 6 (u 3))
    (finiteScaleMonomial_good 5 (u 4)) (finiteScaleMonomial_good 3 (u 9))
    (finiteScaleMonomial_good 0 (u 5))
    (finiteScaleMonomial_good 2 (u 7)) (finiteScaleMonomial_good 1 (u 8)) δI hdρ j hphys
  change finiteScalePick j ((finiteLowSlope (Ylift.map ψ) (mapRowInput ψ wlift) (ψ elift)).coeff j)=0 at hpr
  rw [show Ylift.map ψ=NormalB.target (fun l=>finiteJetMonomial l.val (ρ (y l))) from finiteScaleTarget_jet ρ y,
    show mapRowInput ψ wlift=finiteLowRowJet (ρ∘u) from finiteLowRow_jet ρ u,
    show ψ elift=finiteJetMonomial 3 (ρ (u 9)) from finiteScaleMonomial_jet ρ 3 (u 9)] at hpr
  exact hpr

#print axioms secondFinite_actual_constant_low_projection
end
end MultiplicationBudget.BReflection.Semilinear
