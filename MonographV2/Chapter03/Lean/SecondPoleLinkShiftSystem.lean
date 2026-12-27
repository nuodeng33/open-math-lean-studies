import SecondPoleLinkShiftReadSmall
import SecondPoleLinkShiftReadMiddle
import SecondPoleLinkShiftReadLateral
import SecondPoleLinkShiftReadMixed
import SecondPoleLinkShiftRecipeSmall
import SecondPoleLinkShiftRecipeLarge

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open MultiplicationBudget.Ch3Shift
open MF25.ReflectionSixthPacket.RatJet MultiplicationBudget.BReflection.TransferBase64
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 26000
variable {E : Type} [Field E] [CharZero E]

def dispValue (x : ℕ→E) (p : RP) := evalR 41 (dispSubstitute x) p

/-- The eight physical equations obtained after division at the bounded
displacement scale. The final mixed identity includes the fifth high
intercept, clearing the singular term from the low seventh row. -/
structure DispSystem (x : ℕ→E) : Prop where
  h0 : dispValue x biProjectedRow0=0
  h1 : dispValue x dispSourceB+x 2*x 6-x 4=0
  h3 : dispValue x dispSourceC+x 6*(dispValue x biProjectedRow1-3*x 2)-5*x 4=0
  h4 : dispValue x biProjectedRow3+2*x 9=0
  h5 : 2*x 7-3*x 0-(1/8)*(x 8*x 10)-dispValue x dispSourceP=0
  h6 : dispValue x biProjectedRow5-3*x 1=0
  h7 : dispValue x biProjectedRow6-2*dispValue x biProjectedRow4+
       2*(x 0*dispValue x biProjectedRow5)+x 4*dispValue x chartPacked044Value681+
       x 3*(x 6-2*x 5)+2*(x 13*x 9-2*(x 24*x 9))=0
  h9 : dispValue x biProjectedRow8-
       (x 13*dispValue x biProjectedRow5-2*(x 24*dispValue x biProjectedRow5))-
       dispValue x dispSourceC+5*dispValue x dispSourceB+
       x 5*(16*x 2-2*dispValue x biProjectedRow1)-x 3=0

theorem disp_system_vanishing (x : ℕ→E) (h : DispSystem x)
    (h2 : evalR 41 x rawResidue2=0)
    (h8 : evalR 41 x rawResidue8=0) (h10 : evalR 41 x rawResidue10=0) :
    Vanishing x := by
  have h0 : evalR 41 x rawResidue0=0 := by
    rw [disp_recipe_0,←disp_read_0]
    exact h.h0
  have h5 : evalR 41 x rawResidue5=0 := by
    rw [disp_recipe_5,←disp_read_P]
    exact h.h5
  have h6 : evalR 41 x rawResidue6=0 := by
    rw [disp_recipe_6,←disp_read_5,←disp_read_0]
    change dispValue x biProjectedRow5-3*x 1-dispValue x biProjectedRow0=0
    rw [h.h0,h.h6,sub_zero]
  refine ⟨h0,?_,h2,?_,?_,h5,h6,?_,h8,?_,h10⟩
  · rw [disp_recipe_1,←disp_read_B]
    exact h.h1
  · rw [disp_recipe_3,←disp_read_C,←disp_read_1]
    exact h.h3
  · rw [disp_recipe_4,←disp_read_3]
    exact h.h4
  · rw [disp_recipe_7,h5,h6,h0,←disp_read_6,←disp_read_4,←disp_read_5,←disp_read_J]
    simp only [mul_zero,add_zero,sub_zero]
    exact h.h7
  rw [disp_recipe_9,h0,h2,←disp_read_8,←disp_read_5,←disp_read_C,←disp_read_B,←disp_read_1]
  simp only [mul_zero,sub_zero,add_zero]
  exact h.h9

#print axioms dispValue
#print axioms DispSystem
#print axioms disp_system_vanishing
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole
