import SecondPoleLinkJetTransfer

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open Polynomial MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB MultiplicationBudget.StagesB
noncomputable section
set_option maxHeartbeats 560000
set_option maxRecDepth 24000

open MF25.ReflectionSixthPacket.RatJet MultiplicationBudget.BReflection.TransferBase64
local instance localRatJetMatch (T : Type) [CommRing T] [Algebra ℚ T] : Algebra ℚ (DualNumber T) :=
  secondDualRatAlgebra T

variable {E : Type} [CommRing E] [Nontrivial E] [Algebra ℚ E]

theorem jet_divided_assignment (y : Fin 31 → E) (u : Fin 10 → E) (x d : E) :
    let Y := NormalB.target (fun j => finiteJetMonomial j.val (y j))
    let w := finiteLowRowJet u
    let s := biChartAssignment y u x d
    let A := jetDivided Y w (finiteJetMonomial 0 x) (finiteJetMonomial 0 d)
    finiteScalePick 2 A.1=evalR 41 s chartPacked044Value680 ∧
    finiteScalePick 1 A.2.1=evalR 41 s chartPacked044Value681 ∧
    finiteScalePick 3 A.2.2=evalR 41 s chartPacked044Value682 := by
  let s := biChartAssignment y u x d
  let z := finiteBiLabels s
  have hy : biActualY z=NormalB.target (fun j => finiteJetMonomial j.val (y j)) := by
    unfold z s
    rw [biNormalizedTarget,biChartAssignment_labels]
  have hw : biActualInput z=finiteLowRowJet u := by
    unfold z s
    rw [biNormalizedInput,biChartAssignment_fields]
  have hz : z 4=finiteJetMonomial 0 x := rfl
  have hd : z 6=finiteJetMonomial 0 d := rfl
  have graph := jet_expr_graph z (finiteBiLabels_first s) (finiteBiLabels_second s)
  rw [hy,hw,hz,hd] at graph
  dsimp only
  rw [graph]
  exact ⟨jet_expr_A s,jet_expr_B s,jet_expr_C s⟩

#print axioms jet_divided_assignment
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole
