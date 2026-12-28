module

public import PairC.Data

/-! PAIR-CHARTS. The five normalized square equations needed to exclude all other infinite positions. -/
@[expose] public section
namespace MultiplicationBudget.PairC
open Filter Topology Set ABCCommon
noncomputable section

def leading (y : Data) (t : ℝ) := 4+t*((y.2.1 0)^2-4*y.2.2 0)
def middle₁ (y : Data) (t : ℝ) := y.2.1 0*(t*y.2.1 1+y.1 2)-2*(t*y.2.2 1+y.1 5)
def middle₂ (y : Data) (t : ℝ) := y.2.1 0*(t*y.2.1 2+y.1 3)-2*(t*y.2.2 2+y.1 6)
def last₁ (y : Data) (t : ℝ) := -2*(y.2.1 1+y.2.1 0*y.1 5)+4*t*y.2.2 3
def last₂ (y : Data) (t : ℝ) := -2*(y.2.1 2+y.2.1 0*y.1 6)+4*t*y.2.2 4-4*ρ y.1

structure Scaled (y : Data) (x : Four) (t : ℝ) : Prop where
  head : x 0^2 * t = leading y t
  m₁ : x 0*x 2*t = middle₁ y t
  m₂ : x 0*x 3*t = middle₂ y t
  l₁ : y.1 2*(1+(x 1*t)^2) = 2*(x 1*t)*(x 2*t+x 0*t*y.1 5)+t*last₁ y t
  l₂ : y.1 3*(1+(x 1*t)^2) = 2*(x 1*t)*(x 3*t+x 0*t*y.1 6)+t*last₂ y t

variable {p : Base} {K N : Six} {x : Four} {a : Aux} {j b r s t : ℝ} {y : Data}

set_option maxHeartbeats 550000 in
theorem scaled_rows (h : q y.1 x = trial y.1 y.2.1 y.2.2 b) (hb : b ≠ 0) :
    Scaled y x b⁻¹ := by
  have row (i : Fin 6) := congrFun h i
  have h₀ := row 0
  have h₁ := row 1
  have h₂ := row 2
  have h₃ := row 3
  have h₄ := row 4
  change x 0^2 = y.2.1 0^2-4*(y.2.2 0-b*1) at h₀
  change 2*x 0*x 2 = 2*y.2.1 0*(y.2.1 1+b*y.1 2)-4*(y.2.2 1-b*(-y.1 5)) at h₁
  change 2*x 0*x 3 = 2*y.2.1 0*(y.2.1 2+b*y.1 3)-4*(y.2.2 2-b*(-y.1 6)) at h₂
  change 2*x 1*x 2-y.1 2*x 1^2+2*x 0*x 1*y.1 5 =
    2*b*(y.2.1 1+b*y.1 2)-y.1 2*b^2+2*y.2.1 0*b*y.1 5-4*(y.2.2 3-b*0) at h₃
  change 2*x 1*x 3-y.1 3*x 1^2+2*x 0*x 1*y.1 6 =
    2*b*(y.2.1 2+b*y.1 3)-y.1 3*b^2+2*y.2.1 0*b*y.1 6-4*(y.2.2 4-b*ρ y.1) at h₄
  constructor
  · rw [leading,h₀];field_simp;ring
  · rw [middle₁];field_simp;linear_combination h₁ / 2
  · rw [middle₂];field_simp;linear_combination h₂ / 2
  · rw [last₁];field_simp;linear_combination - h₃
  rw [last₂];field_simp;linear_combination - h₄

end
end MultiplicationBudget.PairC
