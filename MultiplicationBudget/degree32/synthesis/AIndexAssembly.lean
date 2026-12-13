import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

namespace MF25.AIndexAssembly

theorem orientation (P Q C τ t : ℝ) (hp : P ≠ 0) (hq : Q ≠ 0) (hτ : τ ≠ 0)
    (ht : t ≠ 0) (hs : 0 < Q*t*τ) :
    0 < 13*C*τ^7/(16*P*Q^3*t^27) ↔ 0 < C*P := by
  have hpos : 0 < 13*τ^6*(Q*t*τ)/(16*P^2*Q^4*t^28) := by positivity
  have he : 13*C*τ^7/(16*P*Q^3*t^27) = (C*P)*(13*τ^6*(Q*t*τ)/(16*P^2*Q^4*t^28)) := by
    field_simp
  rw [he, mul_pos_iff_of_pos_right hpos]

theorem index_sum (I L n e chi J5 J6 G0 Bsum a eta Z : ℤ)
    (hi : 2*I = 2-L-n-e+2*chi+J5+J6+2*G0+Bsum)
    (hb : Bsum = (2*7)+4+2+2+(-1+a)+(1+e)-3-eta+a+2*Z) :
    2*I = 21-eta+2*a-L-n+2*chi+J5+J6+2*G0+2*Z := by
  linear_combination hi + hb

theorem residual (F D j n G1 tau y : ℤ)
    (he : F-D+j*(6-n)-2*G1 = 4*j+2*j-2*j+(F+tau-y)+(y-D)-tau+tau-tau) :
    2*G1 = (2-n)*j := by
  linear_combination -he

#print axioms orientation
#print axioms index_sum
#print axioms residual

end MF25.AIndexAssembly
