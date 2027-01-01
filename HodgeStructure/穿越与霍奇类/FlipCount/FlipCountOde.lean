import FlipCountShape

namespace FlipCount

open Polynomial

theorem scalar (u v x : ℤ[X]) (hu : u=1+x) (hv : v=1-x) :
    (C (21:ℤ) * u^20 * 1 * v^124 + u^21 * (C (124:ℤ)*v^123*(-1))) * (1-x^2) =
      C (-103:ℤ) * (u^21*v^124) - C (145:ℤ) * (u^21*v^124*x) := by
  rw [← factored, show 1-x^2=u*v by rw [hu,hv]; ring]
  rw [← hv, ← hu]
  norm_num
  ring

theorem identity :
    derivative P - derivative P * X^2 = C (-103:ℤ)*P - C (145:ℤ)*(P*X) := by
  rw [show derivative P - derivative P * X^2 = derivative P * (1-X^2) by ring]
  unfold P
  rw [derivative_mul,derivative_pow,derivative_pow,map_add,map_sub,derivative_one,derivative_X,
      zero_add,zero_sub]
  exact scalar _ _ _ rfl rfl

end FlipCount
