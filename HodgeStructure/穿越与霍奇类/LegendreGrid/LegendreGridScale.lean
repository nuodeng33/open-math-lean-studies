import LegendreGridFixed
import Mathlib.Algebra.Order.Star.Real

namespace LegendreGrid

open Matrix

variable {I : Type*} [Fintype I] [DecidableEq I]

noncomputable def toR : Matrix I I ℤ →+* Matrix I I ℝ :=
  (Int.castRingHom ℝ).mapMatrix

theorem cast_det (A : Matrix I I ℤ) : (toR A).det = (A.det : ℝ) :=
  ((Int.castRingHom ℝ).map_det A).symm

theorem cast_transpose (A : Matrix I I ℤ) : toR Aᵀ = (toR A)ᵀ := rfl

theorem cast_mul_self (A : Matrix I I ℤ) : (toR (Aᵀ * A)).PosSemidef := by
  rw [map_mul, cast_transpose]
  simpa using posSemidef_conjTranspose_mul_self (toR A)

theorem cast_ones : (toR (allOnes I)).PosSemidef := by
  let U : Matrix Unit I ℝ := of fun _ _ => 1
  have h : toR (allOnes I) = Uᴴ * U := by
    ext i j
    simp [toR, allOnes, U, Matrix.mul_apply]
  rw [h]
  exact posSemidef_conjTranspose_mul_self U

theorem cast_scalar (r : ℤ) (A : Matrix I I ℤ) :
    toR (r • A) = (r : ℝ) • toR A := by
  rw [map_zsmul, Int.cast_smul_eq_zsmul]

theorem matrix_bound {A B C : Matrix I I ℤ} {p : ℤ} (hp : 18 ≤ p)
    (h : (2 : ℤ) • (Aᵀ * A) = Bᵀ * B + (4 : ℤ) • (Cᵀ * C) +
         (p - 1) • allOnes I + (p - 18) • (1 : Matrix I I ℤ)) :
    (p - 18) ^ Fintype.card I ≤ 2 ^ Fintype.card I * (A.det ^ 2) := by
  have hh := congrArg toR h
  simp only [map_add, cast_scalar, map_one] at hh
  have hpos : 0 ≤ ((p - 1 : ℤ) : ℝ) := by exact_mod_cast (show 0 ≤ p - 1 by omega)
  have hp' : 0 ≤ ((p - 18 : ℤ) : ℝ) := by exact_mod_cast (show 0 ≤ p - 18 by omega)
  have ht : 0 ≤ ((4 : ℤ) : ℝ) := by norm_num
  have hx := floor_det (((cast_mul_self B).add ((cast_mul_self C).smul ht)).add
    (cast_ones.smul hpos)) hp'
  rw [← hh, det_smul, cast_det, det_mul, det_transpose] at hx
  rw [sq]
  exact_mod_cast hx

end LegendreGrid
