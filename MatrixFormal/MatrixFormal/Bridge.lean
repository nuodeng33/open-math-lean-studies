import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Algebra.Polynomial.Roots

/-! Algebraic conclusions of an exact characteristic-polynomial certificate for IE-28. -/
namespace MatrixFormal

open Polynomial

abbrev Mat4 (K : Type*) := Matrix (Fin 4) (Fin 4) K

/-- Over a field, vanishing of the fourth power and characteristic polynomial X⁴
are equivalent for four-stage matrices. -/
theorem pow_four_eq_zero_iff_charpoly {K : Type*} [Field K] (M : Mat4 K) :
    M ^ 4 = 0 ↔ M.charpoly = X ^ 4 := by
  constructor
  · intro h
    have hp := Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent
      (M := M) (show IsNilpotent M from ⟨4, h⟩)
    simpa [isNilpotent_iff_eq_zero, sub_eq_zero] using hp
  · intro hp
    simpa [hp] using M.aeval_self_charpoly

/-- Equality of the four coefficients below the leading term establishes equality
of any two monic quartics. -/
theorem monic_quartic_ext {K : Type*} [Field K] {p q : K[X]}
    (hp : p.Monic) (hq : q.Monic) (dp : p.natDegree = 4) (dq : q.natDegree = 4)
    (h : ∀ i : Fin 4, p.coeff i = q.coeff i) : p = q := by
  ext i
  by_cases hi : i < 4
  · exact h ⟨i, hi⟩
  by_cases eq : i = 4
  · subst i
    calc
      p.coeff 4 = 1 := by rw [← dp]; exact hp
      _ = q.coeff 4 := by rw [← dq]; exact hq.symm
  · have gt : 4 < i := by omega
    rw [coeff_eq_zero_of_natDegree_lt (dp ▸ gt), coeff_eq_zero_of_natDegree_lt (dq ▸ gt)]

/-- Interpret the determinant reduction in the order in which the preconditioner
occurs: a certificate for D A⁻¹ yields a fourth-power bound on I − D⁻¹ A. -/
theorem preconditioned_pow_four_of_charpoly {K : Type*} [Field K] (A D : (Mat4 K)ˣ)
    (cert : ((D : Mat4 K) * (↑A⁻¹ : Mat4 K)).charpoly = (X - 1) ^ 4) :
    (1 - (↑D⁻¹ : Mat4 K) * (A : Mat4 K)) ^ 4 = 0 := by
  let u : (Mat4 K)ˣ := A⁻¹ * D
  have poly : (u : Mat4 K).charpoly = (X - 1) ^ 4 :=
    (Matrix.charpoly_mul_comm (↑A⁻¹ : Mat4 K) (D : Mat4 K)).trans cert
  have vanish : ((u : Mat4 K) - 1) ^ 4 = 0 := by
    simpa [poly] using (u : Mat4 K).aeval_self_charpoly
  have comm : Commute (↑u⁻¹ : Mat4 K) (u : Mat4 K) := by
    show (↑u⁻¹ : Mat4 K) * (u : Mat4 K) = (u : Mat4 K) * (↑u⁻¹ : Mat4 K)
    simp
  have factor : (1 - (↑u⁻¹ : Mat4 K)) = (↑u⁻¹ : Mat4 K) * ((u : Mat4 K) - 1) := by
    rw [mul_sub]; simp
  change (1 - (↑u⁻¹ : Mat4 K)) ^ 4 = 0
  rw [factor, (comm.sub_right (Commute.one_right _)).mul_pow, vanish, mul_zero]

/-- The determinant of the real (or infinite-field) pencil determines the
characteristic polynomial of its right-normalized matrix. -/
theorem charpoly_of_pencil {K : Type*} [Field K] [Infinite K]
    (W : (Mat4 K)ˣ) (B : Mat4 K)
    (cert : ∀ x : K, (x • (W : Mat4 K) - B).det = (W : Mat4 K).det * (x - 1) ^ 4) :
    (B * (↑W⁻¹ : Mat4 K)).charpoly = (X - 1) ^ 4 := by
  apply Polynomial.funext
  intro x
  rw [Matrix.eval_charpoly]
  have factor :
      (Matrix.scalar (Fin 4) x - B * (↑W⁻¹ : Mat4 K)) * (W : Mat4 K) = x • (W : Mat4 K) - B := by
    rw [sub_mul, Matrix.scalar_apply, ← Matrix.smul_eq_diagonal_mul, mul_assoc]
    simp
  apply mul_right_cancel₀ (Matrix.isUnits_det_units W).ne_zero
  calc
    _ = (x • (W : Mat4 K) - B).det := by rw [← Matrix.det_mul, factor]
    _ = (W : Mat4 K).det * (x - 1) ^ 4 := cert x
    _ = _ := by simp [mul_comm]

/-- Specialization for collocation, A = W W'⁻¹. The drawing of the
diagonal matrix and the integrals are handled by the caller. -/
theorem collocation_pow_four_of_pencil {K : Type*} [Field K] [Infinite K]
    (W W' D : Mat4 K) (hw : IsUnit W.det) (hw' : IsUnit W'.det)
    (hd : IsUnit D.det)
    (cert : ∀ x : K, (x • W - D * W').det = W.det * (x - 1) ^ 4) :
    (1 - D⁻¹ * (W * W'⁻¹)) ^ 4 = 0 := by
  obtain ⟨w, rfl⟩ := (Matrix.isUnit_iff_isUnit_det W).mpr hw
  obtain ⟨w', rfl⟩ := (Matrix.isUnit_iff_isUnit_det W').mpr hw'
  obtain ⟨d, rfl⟩ := (Matrix.isUnit_iff_isUnit_det D).mpr hd
  have poly := charpoly_of_pencil w ((d : Mat4 K) * (w' : Mat4 K)) cert
  rw [← Matrix.coe_units_inv w', ← Matrix.coe_units_inv d]
  apply preconditioned_pow_four_of_charpoly (w * w'⁻¹) d
  simpa only [mul_inv_rev, inv_inv, Units.val_mul, mul_assoc] using poly
end MatrixFormal
