import AbelVolumeTail

/-!
The constant function on a positive dimensional Jacobian has square zero
for Euler convolution. Its action on all other functions factors through
the Euler integral. No integral domain hypothesis is imposed here.
-/

namespace AbelVolume
open Polynomial

variable {R : Type*} [CommRing R]

theorem first_order (P W : R) (hW : W^2 = 0) (k : ℕ) :
    (P + W) ^ (k+1) = P ^ (k+1) + (k+1 : ℕ) * P^k * W := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [pow_succ (P + W), ih]
      calc
        _ = P ^ (k+1+1) + (k+1+1 : ℕ) * P^(k+1) * W +
            (k+1 : ℕ) * P^k * W^2 := by push_cast; ring
        _ = _ := by rw [hW, mul_zero, add_zero]

theorem constant_square (w : R) (hw : w ^ 2 = 0) (Q : R[X]) :
    (C w * Q) ^ 2 = 0 := by
  rw [mul_pow, ← map_pow, hw, map_zero, zero_mul]

theorem integral_action (w : R) (χ : R →+* R)
    (hw : ∀ x, w * x = w * (χ x)) (Q : R[X]) :
    C w * Q = C w * Q.map χ := by
  ext i
  rw [coeff_C_mul, coeff_C_mul, coeff_map, hw]

theorem integral_product (χ : R →+* R) (P J : R[X]) {e M : ℕ}
    (hp : P.map χ = (1 + X) ^ e) (hj : J.map χ = (1 + X) ^ M) (k : ℕ) :
    (P^k * J).map χ = (1 + X) ^ (k*e + M) := by
  rw [Polynomial.map_mul, Polynomial.map_pow, hp, hj, ← pow_mul, ← pow_add,
      Nat.mul_comm e k]

theorem only_peak (P J : R[X]) {e M : ℕ} (hp : P.natDegree ≤ e)
    (hj : J.natDegree ≤ M) (h : ℕ) :
    (P^h * J).coeff (h*e + M) = P.coeff e ^ h * J.coeff M := by
  rw [coeff_mul_add_eq_of_natDegree_le (natDegree_pow_le_of_le h hp) hj,
    coeff_pow_of_natDegree_le hp]

end AbelVolume
