import SecondPoleLinkShiftAssemble
namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open MultiplicationBudget.Ch3Shift
open MF25.ReflectionSixthPacket.RatJet MultiplicationBudget.BReflection.TransferBase64
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 26000
variable {E : Type} [Field E] [CharZero E]

def dispRecipe7 : DispRecipe :=
  .add (.sub (.sub (.sub
    (.add
    (.add
    (.add
    (.add
    (.add (.sub (.row dispList6) (.scale (2) (.row dispList4))) (.scale (2) (.times 0 (.row dispList5)))) (.times 4 (.row dispListJ))) (.times 3 (.sub (.var 6) (.scale (2) (.var 5))))) (.scale (2) (.sub (.times 13 (.var 9)) (.scale (2) (.times 24 (.var 9)))))) (.scale (2) (.times 1 (.row rawResidue5)))) (.scale (2) (.times 0 (.row rawResidue6)))) (.scale (1/12) (.times 8 (.times 10 (.row rawResidue6))))) (.scale (2) (.times 0 (.row rawResidue0)))) (.scale (1/4) (.times 8 (.times 10 (.row rawResidue0))))

theorem disp_recipe_7 (x : ℕ→E) :
    evalR 41 x rawResidue7=((((((((((evalR 41 x dispList6-((2)*evalR 41 x dispList4))+((2)*(x 0*evalR 41 x dispList5)))+(x 4*evalR 41 x dispListJ))+(x 3*(x 6-((2)*x 5))))+((2)*((x 13*x 9)-((2)*(x 24*x 9)))))+((2)*(x 1*evalR 41 x rawResidue5)))-((2)*(x 0*evalR 41 x rawResidue6)))-((1/12)*(x 8*(x 10*evalR 41 x rawResidue6))))-((2)*(x 0*evalR 41 x rawResidue0)))+((1/4)*(x 8*(x 10*evalR 41 x rawResidue0)))) := by
  have h0 : algebraMap ℚ E (2)=(2:E) := by norm_num
  have h1 : algebraMap ℚ E (1/12)=(1/12:E) := by norm_num [map_div₀]
  have h2 : algebraMap ℚ E (1/4)=(1/4:E) := by norm_num [map_div₀]
  rw [DispRecipe.check x rawResidue7 dispRecipe7 (by decide +kernel) (by decide +kernel)]
  simp only [dispRecipe7,DispRecipe.value,h0,h1,h2]

#print axioms dispRecipe7
#print axioms disp_recipe_7

def dispRecipe9 : DispRecipe :=
  .sub (.sub
    (.add
    (.add
    (.add (.sub (.sub (.row dispList8) (.sub (.times 13 (.row dispList5)) (.scale (2) (.times 24 (.row dispList5))))) (.row dispListC)) (.scale (5) (.row dispListB))) (.times 5 (.sub (.scale (16) (.var 2)) (.scale (2) (.row dispList1))))) (.sub (.times 13 (.row rawResidue0)) (.scale (2) (.times 24 (.row rawResidue0))))) (.var 3)) (.scale (1/8) (.times 8 (.times 10 (.row rawResidue2))))

theorem disp_recipe_9 (x : ℕ→E) :
    evalR 41 x rawResidue9=(((((((evalR 41 x dispList8-((x 13*evalR 41 x dispList5)-((2)*(x 24*evalR 41 x dispList5))))-evalR 41 x dispListC)+((5)*evalR 41 x dispListB))+(x 5*(((16)*x 2)-((2)*evalR 41 x dispList1))))+((x 13*evalR 41 x rawResidue0)-((2)*(x 24*evalR 41 x rawResidue0))))-x 3)-((1/8)*(x 8*(x 10*evalR 41 x rawResidue2)))) := by
  have h0 : algebraMap ℚ E (2)=(2:E) := by norm_num
  have h1 : algebraMap ℚ E (5)=(5:E) := by norm_num
  have h2 : algebraMap ℚ E (16)=(16:E) := by norm_num
  have h3 : algebraMap ℚ E (1/8)=(1/8:E) := by norm_num [map_div₀]
  rw [DispRecipe.check x rawResidue9 dispRecipe9 (by decide +kernel) (by decide +kernel)]
  simp only [dispRecipe9,DispRecipe.value,h0,h1,h2,h3]

#print axioms dispRecipe9
#print axioms disp_recipe_9
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole
