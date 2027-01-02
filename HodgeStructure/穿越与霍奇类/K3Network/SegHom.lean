import SegCore

namespace KSSegre
variable {R : Type} [CommRing R]

theorem scale (N j c : R) (m : ℕ) :
    (mulPow (c*N) (c^2*j) m).1 = c^m * (mulPow N j m).1 ∧
    c * (mulPow (c*N) (c^2*j) m).2 = c^m * (mulPow N j m).2 := by
  induction m with
  | zero => simp [mulPow]
  | succ m ih =>
    simp only [mulPow, ih.1, pow_succ c m]
    constructor
    · linear_combination (c*j)*ih.2
    · linear_combination (c*N)*ih.2

def kernel (X Y k a : R) (m : ℕ) :=
  (mulPow (X*Y + k*a) (X*Y*((Y+a)*(X-a))) m).2

def base (X Y D k l c a : R) (m : ℕ) :=
  c^2*((l*D^m)^2 - 2*l*((Y+a)*(X-a))*(X*Y)*kernel X Y k a m -
    ((Y+a)*(X-a))*(X*Y)*(a^m)^2)

theorem specKernel (X Y k u : R) (m : ℕ) :
    X*Y*kernel X Y k (X*Y*u) m =
    (X*Y)^m * (mulPow (1+k*u) (bracket X Y u) m).2 := by
  unfold kernel
  rw [show X*Y+k*(X*Y*u)=X*Y*(1+k*u) by ring,
      show X*Y*((Y+X*Y*u)*(X-X*Y*u))=(X*Y)^2*bracket X Y u by
        unfold bracket; ring]
  exact (scale _ _ _ _).2

theorem specializeBase (X Y D k l c u : R) (m : ℕ) :
    base X Y D k l c (X*Y*u) m =
      c^2*((l*D^m)^2 -
        2*l*bracket X Y u*(X*Y)^(m+1)*(mulPow (1+k*u) (bracket X Y u) m).2 -
        bracket X Y u*((X*Y)^(m+1))^2*(u^m)^2) := by
  unfold base
  rw [show (Y+X*Y*u)*(X-X*Y*u)=(X*Y)*bracket X Y u by
        unfold bracket; ring, pow_succ (X*Y) m, mul_pow (X*Y) u m]
  linear_combination -2*c^2*l*(X*Y)*bracket X Y u * specKernel X Y k u m

end KSSegre
