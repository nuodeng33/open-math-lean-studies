import KSFullGramShift

namespace KSGram
open KSFull KSClifford Finset
open scoped Matrix
noncomputable section

def realX (g X : M ℝ) := (1/2:ℝ) • (X-g*X*g)
def imagX (g X : M ℝ) := (1/2:ℝ) • (g*X+X*g)

theorem parallelogram (X Y : M ℝ) :
    sq4 (X+Y) + sq4 (X-Y) = (2:ℝ) • (sq4 X + sq4 Y) := by
  funext a b c d
  simp only [Pi.add_apply,Pi.smul_apply,sq4,Matrix.add_apply,Matrix.sub_apply,smul_eq_mul]
  ring

theorem qScale (r : ℝ) (X : M ℝ) : sq4 (r • X) = (r^2) • sq4 X := by
  funext a b c d
  exact scaleSq X r a b c d

theorem shiftReal {g : M ℝ} (h : gᵀ = g) (X : M ℝ) :
    quarter g (sq4 X) = sq4 (realX g X) - sq4 (imagX g X) := by
  have a : (1+g)*X*(1+g)ᵀ = (X+g*X*g)+(g*X+X*g) := by
    rw [Matrix.transpose_add,h,Matrix.transpose_one,add_mul,one_mul,mul_add,mul_one,add_mul]
    abel
  have b : (1-g)*X*(1-g)ᵀ = (X+g*X*g)-(g*X+X*g) := by
    rw [Matrix.transpose_sub,h,Matrix.transpose_one,sub_mul,one_mul,mul_sub,mul_one,sub_mul]
    abel
  have t := eq_sub_of_add_eq' (parallelogram X (g*X*g))
  rw [quarterAt,pullSq,pullSq,pullSq,a,b,h,parallelogram,realX,imagX,qScale,qScale,t]
  module

end
end KSGram
