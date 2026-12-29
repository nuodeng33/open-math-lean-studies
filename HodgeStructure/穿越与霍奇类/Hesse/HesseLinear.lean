import HesseMatrix

noncomputable section
namespace CubicChart
variable {R : Type} [CommRing R]

def param (x y z : R) (c : Fin 28 → R) : R :=
  first x y z (c 0)
    (c 1*x^2 + c 2*y^2 + c 3*z^2)
    (c 4*x^2 + c 5*y^2 + c 6*z^2)
    (c 7*x^2 + c 8*y^2 + c 9*z^2)
    (c 10*x^3 + c 11*x^2*y + c 12*x^2*z + c 13*x*y^2 + c 14*x*y*z + c 15*x*z^2 + c 16*y^3 + c 17*y^2*z + c 18*y*z^2 + c 19*z^3)
    (c 20*x + c 21*y + c 22*z)
    (c 23*x + c 24*y + c 25*z)
    (c 26*x + c 27*y)

def family (x y z : R) (c : Fin 28 → R) : Matrix (Fin 4) (Fin 4) (DualNumber R) :=
  let X := pair x (c 20*x + c 21*y + c 22*z)
  let Y := pair y (c 23*x + c 24*y + c 25*z)
  let Z := pair z (c 26*x + c 27*y)
  matrix X Y Z (pair 2 (c 0))
      (X*X+TrivSqZeroExt.inr (c 1*x^2 + c 2*y^2 + c 3*z^2))
      (Y*Y+TrivSqZeroExt.inr (c 4*x^2 + c 5*y^2 + c 6*z^2))
      (pair 0 (c 7*x^2 + c 8*y^2 + c 9*z^2))
      (pair 0 (c 10*x^3 + c 11*x^2*y + c 12*x^2*z + c 13*x*y^2 + c 14*x*y*z + c 15*x*z^2 + c 16*y^3 + c 17*y^2*z + c 18*y*z^2 + c 19*z^3))

theorem paramEq (x y z : R) (c : Fin 28 → R) :
    TrivSqZeroExt.snd (family x y z c).det = param x y z c := by
  unfold family param
  dsimp only
  rw [determinant,←formula]
  rfl

set_option maxHeartbeats 1400000 in
theorem planeStep (x y z : R) (a b : Fin 28 → R) :
    param x y z (a+b) = param x y z a + param x y z b := by
  simp only [param,first, Pi.add_apply]
  ring

set_option maxHeartbeats 1200000 in
theorem scaledStep (x y z r : R) (a : Fin 28 → R) :
    param x y z (r • a) = r • param x y z a := by
  simp only [param,first, Pi.smul_apply,smul_eq_mul]
  ring

def evalLin (x y z : R) : (Fin 28 → R) →ₗ[R] R where
  toFun := param x y z
  map_add' := planeStep x y z
  map_smul' := scaledStep x y z


end CubicChart
