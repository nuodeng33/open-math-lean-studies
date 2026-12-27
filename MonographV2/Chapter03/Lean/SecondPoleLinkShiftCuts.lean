import SecondPoleLinkJetHeads
import SecondPoleLinkShiftExpr

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open Polynomial MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB MultiplicationBudget.StagesB
open MF25.ReflectionSixthPacket.RatJet MultiplicationBudget.BReflection.TransferBase64
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 28000

local instance localDispCuts (T : Type) [CommRing T] [Algebra ℚ T] : Algebra ℚ (DualNumber T) :=
  secondDualRatAlgebra T

variable {E : Type} [Field E] [Algebra ℚ E]

theorem disp_correct (a b : E) (c : ℚ) (u z₁ z₂ : DualNumber (DualNumber E)) :
    finiteScalePick 3 (u-algebraMap ℚ (DualNumber (DualNumber E)) c*
      (finiteJetMonomial 29 a*z₁+finiteJetMonomial 30 b*z₂))=
      finiteScalePick 3 u-algebraMap ℚ E c*(a*finiteScalePick 2 z₁+b*finiteScalePick 1 z₂) := by
  have hrat : algebraMap ℚ (DualNumber (DualNumber E)) c=finiteBiScalar (algebraMap ℚ E c) :=
    congrArg (fun g:ℚ→+*DualNumber (DualNumber E)=>g c)
      (RingHom.ext_rat (algebraMap ℚ (DualNumber (DualNumber E)))
        ((finiteBiScalar (E:=E)).comp (algebraMap ℚ E)))
  have hA : finiteJetMonomial 29 a=finiteBiScalar a*finiteBiFirst := by
    rw [finiteJetMonomial_bi];norm_num
  have hB : finiteJetMonomial 30 b=finiteBiScalar b*finiteBiSecond := by
    rw [finiteJetMonomial_bi];norm_num
  rw [finiteBiPick3_sub,hrat,finiteBiPick3_scalar_mul,finiteBiPick3_add,
    hA,hB,mul_assoc,mul_assoc,finiteBiPick3_scalar_mul,finiteBiPick3_scalar_mul,
    finiteBiPick3_first_mul,finiteBiPick3_second_mul]

theorem disp_cut_values (y : Fin 31→E) (u : Fin 10→E) :
    let x := biChartAssignment y u 0 0
    let Y := NormalB.target (fun j => finiteJetMonomial j.val (y j))
    let P := finiteLowProgram Y (finiteLowRowJet u) (finiteJetMonomial 3 (u 9))
    let a := fun i => finiteScalePick i (P.coeff i)
    a 11=evalR 41 x biProjectedRow3 ∧ a 10=evalR 41 x biProjectedRow4 ∧
    a 9=evalR 41 x biProjectedRow5 ∧
    a 7-algebraMap ℚ E (1/4)*(y 29*a 10+y 30*a 9)=evalR 41 x biProjectedRow6 ∧
    a 5=evalR 41 x biProjectedRow8 := by
  let x := biChartAssignment y u 0 0
  let Y := NormalB.target (fun j => finiteJetMonomial j.val (y j))
  let P := finiteLowProgram Y (finiteLowRowJet u) (finiteJetMonomial 3 (u 9))
  have ht : modelY x=Y := by unfold modelY x;rw [biChartAssignment_labels]
  have hp : modelLow x=P := by
    rw [modelLow,ht]
    unfold x
    rw [biChartAssignment_fields]
  have hi (i : Fin 7) : jetRead Y P i=evalR 41 x (jetLowRP i) := by
    rw [←hp,←ht,jet_read_program]
  refine ⟨hi 0,hi 1,hi 2,?_,hi 5⟩
  have h29 : Y.coeff 29=finiteJetMonomial 29 (y 29) := by
    unfold Y
    rw [NormalB.target,coeff_add,coeff_X_pow,ite_eq_right (by decide : 29≠32),zero_add]
    exact NormalB.series_get _ (29:Fin 31)
  have h30 : Y.coeff 30=finiteJetMonomial 30 (y 30) := by
    unfold Y
    rw [NormalB.target,coeff_add,coeff_X_pow,ite_eq_right (by decide : 30≠32),zero_add]
    exact NormalB.series_get _ (30:Fin 31)
  have h := hi 3
  change finiteScalePick 3 (corr Y P 7 10 9 (1/4))=evalR 41 x biProjectedRow6 at h
  rw [corr,h29,h30,disp_correct] at h
  exact h

#print axioms disp_correct
#print axioms disp_cut_values
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole
