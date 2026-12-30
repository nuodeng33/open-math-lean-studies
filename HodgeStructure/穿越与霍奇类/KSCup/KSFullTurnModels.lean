import KSFullTurnRule

namespace KSTurn
open Filter Topology
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (Γ V Data Sec)
open KSUnary (ProductRule applyRule composeRule)
variable {A : Type} [AddCommGroup A] [Module ℂ A]
variable {B : Type} [AddCommGroup B] [Module ℂ B]
variable {C : Type} [AddCommGroup C] [Module ℂ C]
variable [FiniteDimensional ℂ A] [FiniteDimensional ℂ B] [FiniteDimensional ℂ C]

variable (U : KSDeck.System A) (W : KSDeck.System B) (Z : KSDeck.System C)

def reverseStart :
    Diagram (applyRule U W) (composeRule (dual W) (dual U) KSDeck.System.constant)
      (evaluation W) where
  first := evaluation U
  second := transpose U W
  compare _ _ := rfl

def reverseMiddle :
    Diagram (composeRule U W Z) (composeRule (dual Z) (dual W) (dual U))
      (transpose U Z) where
  first := transpose U W
  second := transpose W Z
  compare _ _ := rfl

def reverseEnd :
    Diagram (composeRule U W KSDeck.System.constant) (applyRule (dual W) (dual U))
      (identity (dual U)) where
  first := transpose U W
  second := identity (dual W)
  compare _ _ := rfl

end
end KSTurn