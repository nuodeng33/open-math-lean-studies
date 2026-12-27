import SecondPoleLinkJetDivideBase
import SecondPoleLinkShiftTable

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open Polynomial MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB MultiplicationBudget.StagesB
open MF25.ReflectionSixthPacket.RatJet MultiplicationBudget.BReflection.TransferBase64
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 28000

local instance localDispCoeff (T : Type) [CommRing T] [Algebra ℚ T] : Algebra ℚ (DualNumber T) :=
  secondDualRatAlgebra T

def dispExprP : SecondBiExpr := .lit biDirectDiv016Value162
def dispExprB : SecondBiExpr := .sub (.lit biDirectDiv016Value570)
  (.mul (.lit biDirectDiv017Value136) dispExprP)
def dispExprD : SecondBiExpr := .sub (.lit biDirectDiv016Value667)
  (.mul (.lit biDirectDiv017Value135) dispExprP)
def dispExprC : SecondBiExpr := .sub (.sub (.lit biDirectDiv016Value666)
  (.mul (.lit biDirectDiv017Value237) dispExprP)) (.scale (1/8) (.add
    (.mul (.lit biDirectDiv000Value11) dispExprB)
    (.mul (.lit biDirectDiv000Value10) dispExprD)))

variable {K : Type} [CommRing K] [Nontrivial K] [Algebra ℚ K]

/-- The intercept read in the genuine section before clearing the translations.
Only the linear and mixed components will be retained. -/
def dispIntercept (V P : K[X]) (i : ℕ) := P.coeff i-V.coeff i*P.coeff 8

theorem disp_expr_high (x : ℕ→K) (h₁ : (x 43)^2=0) (h₂ : (x 44)^2=0) :
    let Y := biActualY x
    let T := sectionT Y (biActualInput x)
    let P := pOf Y T
    let I := dispIntercept (vOf Y T) P
    P.coeff 8=secondBiExprEval x dispExprP ∧
    I 6=secondBiExprEval x dispExprB ∧ I 5=secondBiExprEval x dispExprD ∧
    I 3-algebraMap ℚ K (1/8)*(Y.coeff 29*I 6+Y.coeff 30*I 5)=
      secondBiExprEval x dispExprC := by
  dsimp only
  rw [(biActual_HighVP x h₁ h₂).1,(biActual_HighVP x h₁ h₂).2]
  simp only [dispIntercept,biActualY,slotPoly_coeff]
  exact ⟨rfl,rfl,rfl,rfl⟩

variable {E : Type} [CommRing E] [Algebra ℚ E]

theorem disp_expr_select_P (x : ℕ→E) :
    finiteScalePick 0 (secondBiExprEval (finiteBiLabels x) dispExprP)=evalR 41 x dispSourceP :=
  jet_expr_select x 0 dispExprP dispSourceP (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem disp_expr_select_B (x : ℕ→E) :
    finiteScalePick 2 (secondBiExprEval (finiteBiLabels x) dispExprB)=evalR 41 x dispSourceB :=
  jet_expr_select x 2 dispExprB dispSourceB (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem disp_expr_select_D (x : ℕ→E) :
    finiteScalePick 1 (secondBiExprEval (finiteBiLabels x) dispExprD)=evalR 41 x dispSourceD :=
  jet_expr_select x 1 dispExprD dispSourceD (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem disp_expr_select_C (x : ℕ→E) :
    finiteScalePick 3 (secondBiExprEval (finiteBiLabels x) dispExprC)=evalR 41 x dispSourceC :=
  jet_expr_select x 3 dispExprC dispSourceC (by decide +kernel) (by decide +kernel) (by decide +kernel)

#print axioms dispExprP
#print axioms dispExprB
#print axioms dispExprD
#print axioms dispExprC
#print axioms dispIntercept
#print axioms disp_expr_high
#print axioms disp_expr_select_P
#print axioms disp_expr_select_B
#print axioms disp_expr_select_D
#print axioms disp_expr_select_C
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole
