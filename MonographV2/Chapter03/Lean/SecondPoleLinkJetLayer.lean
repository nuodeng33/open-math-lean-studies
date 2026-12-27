import SecondPoleLinkJetClipSix
import SecondPoleLinkJetClipPair
import SecondPoleLinkJetClipNine

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open Polynomial MultiplicationBudget.BRowBridge MF25.ReflectionSixthPacket.RatJet
open MultiplicationBudget.BReflection.QuarterRank
noncomputable section
set_option maxHeartbeats 84500
set_option maxRecDepth 3900

local instance localRatJetLayer (T : Type) [CommRing T] [Algebra ℚ T] : Algebra ℚ (DualNumber T) :=
  secondDualRatAlgebra T

variable {E : Type} [Field E] [Algebra ℚ E]

theorem constant_heads_cuts (x y : ℕ→E) (hx : ∀ j, j≠7 → x j=y j)
    (h1 : x 7=1) (h7 : y 7=0) (h8 : x 8=0) (h9 : x 9=0) (he : x 20=0)
    (hY : biScalarLabels x=biScalarLabels y)
    (hz : ∀ i : Fin 7, finiteScalePick (finiteLowDegree i)
      ((modelLow x-modelLow y).coeff (finiteLowDegree i))=0) : ConstantHeads x := by
  obtain ⟨h₃,h₄,h₅,h₆⟩ := projected_slope_zero x y hY hz
  have h := cLayer_row x y hx h1 h7 h8 h9 he
  exact ⟨h biProjectedRow6 chartPacked004Value0 h₃
      c_layer_value_6 c_layer_exps_6,
    h biProjectedRow7 chartPacked044Value677 h₄
      c_layer_value_7 c_layer_exps_7,
    h biProjectedRow8 chartPacked044Value678 h₅
      c_layer_value_8 c_layer_exps_8,
    h biProjectedRow9 chartPacked044Value679 h₆
      c_layer_value_9 c_layer_exps_9⟩

#print axioms constant_heads_cuts

def parkC (u : Fin 10→E) (c : E) : Fin 10→E :=
  ![u 0,u 1,u 2,u 3,u 4,u 5,c,u 7,u 8,u 9]

def clearC (s : ℕ→E) (j : ℕ) := if j=7 then 0 else s j

omit [Algebra ℚ E] in
theorem clearC_assignment (s : ℕ→E) (j : ℕ) (hj : j≠7) : s j=clearC s j :=
  (ite_eq_right hj).symm

theorem clearC_labels (s : ℕ→E) : biScalarLabels (clearC s)=biScalarLabels s := rfl

theorem clearC_fields (s : ℕ→E) :
    biScalarFields (clearC s)=parkC (biScalarFields s) 0 := by
  have h : biScalarFields (clearC s)=parkC (biScalarFields s) (algebraMap ℚ E (1/1)*0) := rfl
  rwa [mul_zero] at h

#print axioms clearC
#print axioms clearC_assignment
#print axioms clearC_labels
#print axioms clearC_fields

theorem parkC_projection (s : ℕ→E) (z : Fin 31→E) (u : Fin 10→E) (c : E)
    (hy : biScalarLabels s=z) (hu : biScalarFields s=parkC u c) :
    modelLow s=
      finiteLowProgram (NormalB.target (fun j => finiteJetMonomial j.val (z j)))
        {finiteLowRowJet u with c:=finiteJetMonomial 0 c} (finiteJetMonomial 3 (u 9)) := by
  have hw : finiteLowRowJet (parkC u c)={finiteLowRowJet u with c:=finiteJetMonomial 0 c} := by
    apply rowInput_ext <;> rfl
  have he : parkC u c 9=u 9 := rfl
  rw [modelLow,modelY,hy,hu,hw,he]

#print axioms parkC_projection

theorem constant_heads_of_slope (z : Fin 31→E) (u : Fin 10→E) (a b : E)
    (hs : u 7=0) (hr : u 8=0) (he : u 9=0)
    (hz : ∀ i : Fin 7, finiteScalePick (finiteLowDegree i)
      ((finiteLowSlope (NormalB.target (fun j => finiteJetMonomial j.val (z j)))
        (finiteLowRowJet u) (finiteJetMonomial 3 (u 9))).coeff (finiteLowDegree i))=0) :
    ConstantHeads (biChartAssignment z (parkC u 1) a b) := by
  let s := biChartAssignment z (parkC u 1) a b
  have hy : biScalarLabels s=z := biChartAssignment_labels _ _ _ _
  have hu : biScalarFields s=parkC u 1 := biChartAssignment_fields _ _ _ _
  have hv : biScalarFields (clearC s)=parkC u 0 := by
    rw [clearC_fields,hu]
    rfl
  refine constant_heads_cuts s (clearC s) (clearC_assignment s) rfl rfl hs hr ?_
    (clearC_labels s).symm ?_
  · change 3*u 9=0
    rw [he,mul_zero]
  intro i
  have h1 : finiteJetMonomial 0 (1:E)=1 := rfl
  have h0 : finiteJetMonomial 0 (0:E)=0 := rfl
  rw [parkC_projection s z u 1 hy hu,parkC_projection (clearC s) z u 0
    ((clearC_labels s).trans hy) hv,h1,h0]
  exact hz i

#print axioms parkC
#print axioms constant_heads_of_slope
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole
