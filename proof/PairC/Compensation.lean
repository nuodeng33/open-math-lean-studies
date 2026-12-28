module

public import PairC.Turn

/-! PAIR-CHARTS. Quadratic cancellation of both lower coefficients at the double branch. -/
@[expose] public section
namespace MultiplicationBudget.PairC
open Filter Topology Set ABCCommon
noncomputable section

namespace Turn

variable {m k j t : ℝ} (w c A L : ℝ)

set_option maxHeartbeats 900000 in
lemma compensation (hd : det m k j t ≠ 0) :
    M m k j w c A L t + C m k j w c A L t = t^2*J m k j w c A L t := by
  have he : det m k j t * U m k j w c A L t = num m k j w c A L t :=
    mul_div_cancel₀ _ hd
  have hj : det m k j t * J m k j w c A L t = numJ m k j w c A L t :=
    mul_div_cancel₀ _ hd
  apply mul_left_cancel₀ hd
  rw [M,C]
  rw [det,num] at he
  rw [det,numJ] at hj
  rw [det]
  linear_combination
    (1+t*j/2)*lo m t * he - t^2*hj +
    (c*t*(lo m t+hi m k t)+2*j*t*w*lo m t) * slope m k t +
    w*lo m t * cancel m k t

lemma limit_u (m k j w c A L : ℝ) : U m k j w c A L 0 = w := by
  simp [U,num,det,hi,lo]
  ring

lemma limit_c (m k j w c A L : ℝ) : C m k j w c A L 0 = -w := by
  simp [C,lo]

lemma limit_m (m k j w c A L : ℝ) : M m k j w c A L 0 = w := by
  simp [M,lo,limit_u]

end Turn

end
end MultiplicationBudget.PairC
