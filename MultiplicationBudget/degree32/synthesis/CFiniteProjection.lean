import Mathlib.Tactic

namespace MF25.CFiniteProjection

variable {R : Type*} [CommRing R]

def F (k l x y z : R) : R := z - l*x - k*y

theorem first_projection (A B k l χ : R) :
    let h := χ - A*l - B*k + 2*k*l
    let u := 2*k - A
    let v := 2*l - B
    F k l u v (2*k*l - χ) = -h := by
  dsimp [F]
  ring

theorem second_projection (A B k l χ : R) :
    let h := χ - A*l - B*k + 2*k*l
    let u := 2*k - A
    let v := 2*l - B
    F k l (-u) (-v) (2*(A-k)*(B-l) - χ) = 2*u*v - h := by
  dsimp [F]
  ring

theorem kernel_projection (k l j2 j1 : R) :
    F k l j2 j1 (l*j2 + k*j1) = 0 := by
  unfold F
  ring

theorem shifted_projection (A B k l T3 T5 T6 h : R) :
    T3 + (A-k)*T5 + (B-l)*T6 - A*T5 - B*T6 - A*h = F k l T6 T5 T3 - A*h := by
  unfold F
  ring

theorem scaled_identity {K : Type*} [Field K] [CharZero K]
    (t s h0 g0 u v X Y N Z h f : K) (ht : t ≠ 0) (hh : h = t*h0) (hf : f = t*g0) :
    t^2 * ((2*u*v-h)/(4*t^2) + X/t + Y + 2*(s/t^2)*f + t*(s/t^2)^2*h - t*(Z/t+N)) =
      (2*u*v-t*h0)/4 + t*X + t^2*Y + 2*s*t*g0 + s^2*h0 - t^2*Z - t^3*N := by
  rw [hh, hf]
  field_simp
  ring

#print axioms first_projection
#print axioms second_projection
#print axioms kernel_projection
#print axioms shifted_projection
#print axioms scaled_identity

end MF25.CFiniteProjection
