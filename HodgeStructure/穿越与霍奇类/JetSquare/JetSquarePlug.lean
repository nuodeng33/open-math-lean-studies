import JetSquareApprox

namespace JetSquare

open Polynomial

variable {R : Type*} [CommRing R] [Algebra ℚ R]

noncomputable def first (l : ℕ) (p : ℚ[X]) (b t g : R) : R :=
  b^(2*l+1)*g*aeval (g^2*t^2) p

def form (b g v : R) : R := (b^2+g^2)*g^2+v

noncomputable def changed (l : ℕ) (p : ℚ[X]) (b t g v : R) :=
  (first l p b t g)^2+b^(4*l)*v

theorem normalize (l : ℕ) (p : ℚ[X]) (b t g v : R) :
    changed l p b t g v = b^(4*l)*((b*g)^2*(aeval (g^2*t^2) p)^2+v) := by
  unfold changed first
  rw [pow_succ]
  ring

end JetSquare
