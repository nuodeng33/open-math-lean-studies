module

public import AQuadric.Row11
public import AQuadric.Row10
public import AQuadric.Row9
public import AQuadric.Row7

/-! A-QUADRIC-INFINITY. The precise triangular transformation of all four high rows. -/
@[expose] public section
namespace MultiplicationBudget.AQuadric
noncomputable section

namespace Input

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] (d : Input 𝕜) (x : Point 𝕜)

theorem high_gradient (hκ : d.κ ≠ 0) :
    d.Gu x = d.E2 x - d.κ*d.S 14*d.E0 x ∧
    d.Gw x = d.E1 x ∧
    d.Gl x = -d.E3 x + d.κ*(d.S 12-2*d.a*d.S 14)*d.E0 x ∧
    d.E0 x = d.r11 x / d.κ^2 := by
  rw [E3,E2,E1,row9,row10,row7,row11]
  simp only [mul_div_cancel_left₀ _ hκ,mul_div_cancel_left₀ _ (pow_ne_zero 2 hκ)]
  exact ⟨by ring,trivial,by ring,trivial⟩

theorem high_iff (hκ : d.κ ≠ 0) :
    d.High x ↔ d.E0 x = 0 ∧ d.Gu x = 0 ∧ d.Gw x = 0 ∧ d.Gl x = 0 := by
  obtain ⟨hu,hw,hl,_⟩ := d.high_gradient x hκ
  rw [High,hu,hw,hl]
  by_cases h : d.E0 x = 0
  · simp [h,and_left_comm]
  simp [h]

end Input

end
end MultiplicationBudget.AQuadric
