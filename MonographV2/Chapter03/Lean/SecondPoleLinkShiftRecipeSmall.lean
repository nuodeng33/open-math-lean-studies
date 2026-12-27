import SecondPoleLinkShiftAssemble
namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open MultiplicationBudget.Ch3Shift
open MF25.ReflectionSixthPacket.RatJet MultiplicationBudget.BReflection.TransferBase64
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 26000
variable {E : Type} [Field E] [CharZero E]

def dispRecipe0 : DispRecipe :=
  .row dispList0

theorem disp_recipe_0 (x : ℕ→E) :
    evalR 41 x rawResidue0=evalR 41 x dispList0 := by
  rw [DispRecipe.check x rawResidue0 dispRecipe0 (by decide +kernel) (by decide +kernel)]
  simp only [dispRecipe0,DispRecipe.value]

#print axioms dispRecipe0
#print axioms disp_recipe_0

def dispRecipe1 : DispRecipe :=
  .sub
    (.add (.row dispListB) (.times 2 (.var 6))) (.var 4)

theorem disp_recipe_1 (x : ℕ→E) :
    evalR 41 x rawResidue1=((evalR 41 x dispListB+(x 2*x 6))-x 4) := by
  rw [DispRecipe.check x rawResidue1 dispRecipe1 (by decide +kernel) (by decide +kernel)]
  simp only [dispRecipe1,DispRecipe.value]

#print axioms dispRecipe1
#print axioms disp_recipe_1

def dispRecipe2 : DispRecipe :=
  .row dispListD

theorem disp_recipe_2 (x : ℕ→E) :
    evalR 41 x rawResidue2=evalR 41 x dispListD := by
  rw [DispRecipe.check x rawResidue2 dispRecipe2 (by decide +kernel) (by decide +kernel)]
  simp only [dispRecipe2,DispRecipe.value]

#print axioms dispRecipe2
#print axioms disp_recipe_2

def dispRecipe3 : DispRecipe :=
  .sub
    (.add (.row dispListC) (.times 6 (.sub (.row dispList1) (.scale (3) (.var 2))))) (.scale (5) (.var 4))

theorem disp_recipe_3 (x : ℕ→E) :
    evalR 41 x rawResidue3=((evalR 41 x dispListC+(x 6*(evalR 41 x dispList1-((3)*x 2))))-((5)*x 4)) := by
  have h0 : algebraMap ℚ E (3)=(3:E) := by norm_num
  have h1 : algebraMap ℚ E (5)=(5:E) := by norm_num
  rw [DispRecipe.check x rawResidue3 dispRecipe3 (by decide +kernel) (by decide +kernel)]
  simp only [dispRecipe3,DispRecipe.value,h0,h1]

#print axioms dispRecipe3
#print axioms disp_recipe_3

def dispRecipe4 : DispRecipe :=
  .add (.row dispList3) (.scale (2) (.var 9))

theorem disp_recipe_4 (x : ℕ→E) :
    evalR 41 x rawResidue4=(evalR 41 x dispList3+((2)*x 9)) := by
  have h0 : algebraMap ℚ E (2)=(2:E) := by norm_num
  rw [DispRecipe.check x rawResidue4 dispRecipe4 (by decide +kernel) (by decide +kernel)]
  simp only [dispRecipe4,DispRecipe.value,h0]

#print axioms dispRecipe4
#print axioms disp_recipe_4

def dispRecipe5 : DispRecipe :=
  .sub (.sub (.sub (.scale (2) (.var 7)) (.scale (3) (.var 0))) (.scale (1/8) (.times 8 (.var 10)))) (.row dispListP)

theorem disp_recipe_5 (x : ℕ→E) :
    evalR 41 x rawResidue5=(((((2)*x 7)-((3)*x 0))-((1/8)*(x 8*x 10)))-evalR 41 x dispListP) := by
  have h0 : algebraMap ℚ E (2)=(2:E) := by norm_num
  have h1 : algebraMap ℚ E (3)=(3:E) := by norm_num
  have h2 : algebraMap ℚ E (1/8)=(1/8:E) := by norm_num [map_div₀]
  rw [DispRecipe.check x rawResidue5 dispRecipe5 (by decide +kernel) (by decide +kernel)]
  simp only [dispRecipe5,DispRecipe.value,h0,h1,h2]

#print axioms dispRecipe5
#print axioms disp_recipe_5

def dispRecipe6 : DispRecipe :=
  .sub (.sub (.row dispList5) (.scale (3) (.var 1))) (.row dispList0)

theorem disp_recipe_6 (x : ℕ→E) :
    evalR 41 x rawResidue6=((evalR 41 x dispList5-((3)*x 1))-evalR 41 x dispList0) := by
  have h0 : algebraMap ℚ E (3)=(3:E) := by norm_num
  rw [DispRecipe.check x rawResidue6 dispRecipe6 (by decide +kernel) (by decide +kernel)]
  simp only [dispRecipe6,DispRecipe.value,h0]

#print axioms dispRecipe6
#print axioms disp_recipe_6
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole
