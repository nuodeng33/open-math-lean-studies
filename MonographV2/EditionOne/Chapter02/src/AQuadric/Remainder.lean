module

public import AQuadric.Choose

/-! A-QUADRIC-INFINITY. The unshifted mean and its residual in the ordinary polynomial ring. -/
@[expose] public section
namespace MultiplicationBudget.AQuadric
noncomputable section

namespace Input

open Polynomial
variable {𝕜 : Type*} [Field 𝕜] (d : Input 𝕜) (x : Point 𝕜)

def Y := d.target^2 + d.residuePart

def delta := C (1/2) * d.registerJ x + C (x.g-d.κ^3/8)
def mean := d.target + C d.κ⁻¹ * d.delta x

def difference := C d.κ * d.registerF x + d.registerQ x
def remainder := C (d.κ^3) * (d.Y - d.mean x^2) + d.difference x^2

def cleared := C (d.κ^3) * d.residuePart - C (2*d.κ^2)*(d.target*d.delta x)
  - C d.κ*(d.delta x)^2 + d.difference x^2

theorem mean_formula (hk : d.κ ≠ 0) :
    d.mean x = d.target + C (1/(2*d.κ)) * (d.registerF x^2 /ₘ d.target) +
      C (x.g/d.κ-d.κ^2/8) := by
  rw [mean,delta,(d.principal x).1,mul_add,←mul_assoc,←map_mul,←map_mul]
  have h₁ : d.κ⁻¹ * (1/2) = 1/(2*d.κ) := by rw [div_eq_mul_inv,div_eq_mul_inv,mul_inv];ring
  have h₂ : d.κ⁻¹ * (x.g-d.κ^3/8) = x.g/d.κ-d.κ^2/8 := by
    rw [div_eq_mul_inv,div_eq_mul_inv,div_eq_mul_inv,mul_sub]
    rw [←mul_assoc _ (d.κ^3),show d.κ^3=d.κ*d.κ^2 by ring,inv_mul_cancel_left₀ hk]
    ring
  rw [h₁,h₂,add_assoc]

theorem cleared_eq (hk : d.κ ≠ 0) : d.remainder x = d.cleared x := by
  have he : C d.κ*C d.κ⁻¹ = (1:𝕜[X]) := by rw [←map_mul,mul_inv_cancel₀ hk,map_one]
  rw [remainder,cleared,Y,mean,map_pow,map_mul,map_ofNat,map_pow]
  linear_combination
    -(2*C d.κ^2*d.target*d.delta x + (C d.κ^2*C d.κ⁻¹ + C d.κ)*d.delta x^2)*he

end Input

end
end MultiplicationBudget.AQuadric
