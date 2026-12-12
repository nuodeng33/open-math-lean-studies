import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace MF25.EighthSextic

variable {F : Type*} [Field F] [CharZero F]

/-- The two readouts share the same x, y and h. On the exceptional slice
the product term in χ vanishes and ξ becomes affine in m. -/
theorem sextic_readouts (U V W m n : F) :
    let x := U - 2*m
    let y := V - 2*n
    let h := (W - 4*(x*n + y*m) + 4*x*y - 2*m*n)/3
    let χ := h + 2*m*n - 3*m*y - 3*n*x + 4*x*y
    let ξ := -h + 2*m*n - 4*m*y - 4*n*x + 8*x*y
    χ = (W/3 - 7*U*V/24) + (5*m - 15*U/8)*(8*n - 3*V) ∧
    (n = 3*V/8 → ξ = -m*V + (2*U*V - W)/3) := by
  dsimp
  constructor
  · ring
  · intro hn
    rw [hn]
    ring

/-- Eliminate M by adding V times the first equation to eight times the second. -/
theorem second_block {M B K P V G Q : F}
    (e₁ : 8*M + B*K = P)
    (e₂ : -V*M + (G - B*V/8)*K = Q)
    (hG : G ≠ 0) :
    K = (8*Q + V*P)/(8*G) ∧ M = (P - B*K)/8 := by
  have h8 : (8 : F) ≠ 0 := by norm_num
  constructor
  · apply (eq_div_iff (mul_ne_zero h8 hG)).mpr
    linear_combination V*e₁ + 8*e₂
  · apply (eq_div_iff h8).mpr
    linear_combination e₁

#print axioms sextic_readouts
#print axioms second_block

end MF25.EighthSextic
