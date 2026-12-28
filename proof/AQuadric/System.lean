module

public import AQuadric.Coefficient
public import AQuadric.GradientRows

/-! A-QUADRIC-INFINITY. Equivalence with the unscaled polynomial residual, not assuming any of the low equations. -/
@[expose] public section
namespace MultiplicationBudget.AQuadric
noncomputable section

namespace Input

open Polynomial
variable {𝕜 : Type*} [Field 𝕜] (d : Input 𝕜) (x : Point 𝕜)

def projected (i : ℕ) := (d.remainder x).coeff i -
    (d.target /ₘ d.four).coeff i * (d.remainder x).coeff 12

def system := (d.remainder x).coeff 11 = 0 ∧
  d.projected x 10 = 0 ∧ d.projected x 9 = 0 ∧ d.projected x 7 = 0

variable [CharZero 𝕜]

theorem exact_rows (hk : d.κ ≠ 0) :
    d.E0 x = (d.remainder x).coeff 11 / d.κ^2 ∧
    d.E1 x = d.projected x 10 / d.κ ∧ d.E2 x = d.projected x 9 / d.κ ∧
    d.E3 x = d.projected x 7 / d.κ - 2*d.b*d.E1 x - 2*d.a*d.E2 x := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := d.coefficients x hk
  refine ⟨by rw [h₂];exact (d.high_gradient x hk).2.2.2,?_,?_,?_⟩
  · rw [projected,←DQ,d.DQ10,h₁,h₃];rfl
  · rw [projected,←DQ,d.DQ9,h₁,h₄];rfl
  rw [projected,←DQ,d.DQ7,h₁,h₅];rfl

theorem high_system (hk : d.κ ≠ 0) : d.High x ↔ d.system x := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := d.exact_rows x hk
  rw [High,system,h₀,h₃,h₂,h₁]
  simp only [div_eq_zero_iff, hk,pow_ne_zero 2 hk, or_false]
  constructor
  · rintro ⟨a,b,c,e⟩
    refine ⟨a,b,c,?_⟩
    simpa [b,c,div_eq_iff hk] using e
  rintro ⟨a,b,c,e⟩
  exact ⟨a,b,c,by simp [b,c,e]⟩

end Input

end
end MultiplicationBudget.AQuadric
