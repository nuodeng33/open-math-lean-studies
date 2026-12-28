module

public import Mathlib.Data.Rat.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Data.Int.Cast.Lemmas

@[expose] public section
namespace Chapter10.SevenMarkRationalCertificate
theorem rational_det_of_integral {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℤ) (B : Matrix n n ℚ) (k : ℚ)
    (ha : A.det ≠ 0)
    (h : A.map (Int.castRingHom ℚ) = k • B) :
    B.det ≠ 0 := by
  intro hz
  have e := congrArg Matrix.det h
  change ((Int.castRingHom ℚ).mapMatrix A).det = _ at e
  rw [← RingHom.map_det, Matrix.det_smul, hz, mul_zero, Int.coe_castRingHom] at e
  exact ha (Int.cast_eq_zero.mp e)
#print axioms rational_det_of_integral
end Chapter10.SevenMarkRationalCertificate
