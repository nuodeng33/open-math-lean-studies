import SecondFiniteBiJetProjectedRows
import SecondFiniteHighTriple

namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.BRowBridge MF25.ReflectionSixthPacket.RatJet
noncomputable section
variable {E:Type} [Field E] [Algebra ℚ E]
local instance (T:Type) [CommRing T] [Algebra ℚ T]:Algebra ℚ (DualNumber T):=secondDualRatAlgebra T
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000

/-- The original three high chart rows are the selected components of the
actual undisplaced high readouts at precisely the normalized input. -/
theorem biActualHighSelected (x:ℕ→E):∀ i:Fin 3,
    evalR 41 x ((![biProjectedRow0,biProjectedRow1,biProjectedRow2] :Fin 3→RP) i)=
      finiteScalePick 3 (finiteHighTriple
        (NormalB.target (fun j=>finiteJetMonomial j.val (biScalarLabels x j)))
        (finiteLowRowJet (biScalarFields x)) i):=by
  intro i
  let z:=finiteBiLabels x
  have hx:(z 43)^2=0:=finiteBiLabels_first x
  have hy:(z 44)^2=0:=finiteBiLabels_second x
  have hY:=biNormalizedTarget x
  have hw:=biNormalizedInput x
  fin_cases i
  · calc
      _=finiteScalePick 3 (evalR 45 z biHighValue668):=(biProjectedRow0_selected x).symm
      _=_:=by rw [←biActual_h0 z hx hy,hY,hw];rfl
  · calc
      _=finiteScalePick 3 (evalR 45 z biHighValue683):=(biProjectedRow1_selected x).symm
      _=_:=by rw [←biActual_h1 z hx hy,hY,hw];rfl
  · calc
      _=finiteScalePick 3 (evalR 45 z biHighValue690):=(biProjectedRow2_selected x).symm
      _=_:=by rw [←biActual_H z hx hy,hY,hw];rfl

/-- Original seven projected lower equations imply all seven literal chart
rows, including the precise 1/4 and 1/8 mixed corrections. Both genuine
Y0/Y4 constants are kept in the initial polynomial; their absence from
these selected outputs is a checked coefficient identity, not a premise. -/
theorem biActualLowSelected_zero (x:ℕ→E)
    (hz:∀ k:Fin 7,finiteScalePick (finiteLowDegree k)
      ((finiteLowProgram (NormalB.target (fun j=>finiteJetMonomial j.val (biScalarLabels x j)))
      (finiteLowRowJet (biScalarFields x)) (finiteJetMonomial 3 (biScalarFields x 9))).coeff (finiteLowDegree k))=0):
    evalR 41 x biProjectedRow3=0 ∧ evalR 41 x biProjectedRow4=0 ∧
    evalR 41 x biProjectedRow5=0 ∧ evalR 41 x biProjectedRow6=0 ∧
    evalR 41 x biProjectedRow7=0 ∧ evalR 41 x biProjectedRow8=0 ∧ evalR 41 x biProjectedRow9=0:=by
  let z:=finiteBiLabels x
  let Y:=biActualY z
  let P:=finiteLowProgram Y (biActualInput z) (biActualE z)
  have hx:(z 43)^2=0:=finiteBiLabels_first x
  have hy:(z 44)^2=0:=finiteBiLabels_second x
  have hY:=biNormalizedTarget x
  have hw:=biNormalizedInput x
  have he:=biNormalizedE x
  have h (k:Fin 7):finiteScalePick (finiteLowDegree k) (P.coeff (finiteLowDegree k))=0:=by
    unfold P Y z; rw [hY,hw,he];exact hz k
  have h29:Y.coeff 29=finiteJetMonomial 29 (biScalarLabels x 29):=by
    unfold Y z; rw [hY,NormalB.target,coeff_add,coeff_X_pow,ite_eq_right (by decide:29≠32),zero_add]
    exact NormalB.series_get _ (29:Fin 31)
  have h30:Y.coeff 30=finiteJetMonomial 30 (biScalarLabels x 30):=by
    unfold Y z; rw [hY,NormalB.target,coeff_add,coeff_X_pow,ite_eq_right (by decide:30≠32),zero_add]
    exact NormalB.series_get _ (30:Fin 31)
  have h0:finiteScalePick 3 (P.coeff 11)=0:=h 0
  have h1:finiteScalePick 2 (P.coeff 10)=0:=h 1
  have h2:finiteScalePick 1 (P.coeff 9)=0:=h 2
  have h3:finiteScalePick 3 (P.coeff 7)=0:=h 3
  have h4:finiteScalePick 2 (P.coeff 6)=0:=h 4
  have h5:finiteScalePick 1 (P.coeff 5)=0:=h 5
  have h6:finiteScalePick 3 (P.coeff 3)=0:=h 6
  have hc3:finiteScalePick 3 (P.coeff 7-algebraMap ℚ (DualNumber (DualNumber E)) (1/4)*
      (Y.coeff 29*P.coeff 10+Y.coeff 30*P.coeff 9))=0:=by
    rw [h29,h30];exact finiteBi_original_correction _ _ _ _ _ _ h3 h1 h2
  have hc6:finiteScalePick 3 (P.coeff 3-algebraMap ℚ (DualNumber (DualNumber E)) (1/8)*
      (Y.coeff 29*P.coeff 6+Y.coeff 30*P.coeff 5))=0:=by
    rw [h29,h30];exact finiteBi_original_correction _ _ _ _ _ _ h6 h4 h5
  have hv0:=congrArg (finiteScalePick 3) (biActual_raw0 z hx hy)
  have hv1:=congrArg (finiteScalePick 2) (biActual_raw1 z hx hy)
  have hv2:=congrArg (finiteScalePick 1) (biActual_raw2 z hx hy)
  have hv3:=congrArg (finiteScalePick 3) (biActual_corrected3 z hx hy)
  have hv4:=congrArg (finiteScalePick 2) (biActual_raw4 z hx hy)
  have hv5:=congrArg (finiteScalePick 1) (biActual_raw5 z hx hy)
  have hv6:=congrArg (finiteScalePick 3) (biActual_corrected6 z hx hy)
  change finiteScalePick 3 (P.coeff 11)=finiteScalePick 3 (evalR 45 z biActualLowValue964) at hv0
  change finiteScalePick 2 (P.coeff 10)=finiteScalePick 2 (evalR 45 z biActualLowValue986) at hv1
  change finiteScalePick 1 (P.coeff 9)=finiteScalePick 1 (evalR 45 z biActualLowValue984) at hv2
  change finiteScalePick 3 (P.coeff 7-algebraMap ℚ (DualNumber (DualNumber E)) (1/4)*
      (Y.coeff 29*P.coeff 10+Y.coeff 30*P.coeff 9))=finiteScalePick 3 (evalR 45 z biActualLowValue1005) at hv3
  change finiteScalePick 2 (P.coeff 6)=finiteScalePick 2 (evalR 45 z biActualLowValue1000) at hv4
  change finiteScalePick 1 (P.coeff 5)=finiteScalePick 1 (evalR 45 z biActualLowValue999) at hv5
  change finiteScalePick 3 (P.coeff 3-algebraMap ℚ (DualNumber (DualNumber E)) (1/8)*
      (Y.coeff 29*P.coeff 6+Y.coeff 30*P.coeff 5))=finiteScalePick 3 (evalR 45 z biActualLowValue1010) at hv6
  exact ⟨(biProjectedRow3_selected x).symm.trans (hv0.symm.trans h0),
    (biProjectedRow4_selected x).symm.trans (hv1.symm.trans h1),
    (biProjectedRow5_selected x).symm.trans (hv2.symm.trans h2),
    (biProjectedRow6_selected x).symm.trans (hv3.symm.trans hc3),
    (biProjectedRow7_selected x).symm.trans (hv4.symm.trans h4),
    (biProjectedRow8_selected x).symm.trans (hv5.symm.trans h5),
    (biProjectedRow9_selected x).symm.trans (hv6.symm.trans hc6)⟩

#print axioms biActualHighSelected
#print axioms biActualLowSelected_zero
end
end MultiplicationBudget.BReflection.Semilinear
