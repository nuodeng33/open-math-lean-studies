import AbelVolumeAction

namespace AbelVolume

open Polynomial

variable {R : Type*} [CommRing R]

theorem inserted_tail (w : R) (χ : R →+* R)
    (hw : ∀ x, w * x = w * χ x) {P J T : R[X]} {b : R} {e M k : ℕ}
    (hp : P.map χ = (1 + X) ^ e) (hj : J.map χ = (1 + X) ^ M)
    (ht : SignedTail T b (k*e+M)) (hn : 2 ≤ k*e+M) :
    ((((k+1 : ℕ) : R[X]) * P^k * (C w * (X^e * T))) * J).coeff ((k+1)*e+M) = 0 := by
  have hpos : (k+1)*e+M = k*e+M+e := by rw [Nat.succ_mul]; omega
  have he : (((k+1 : ℕ) : R[X]) * P^k * (C w * (X^e * T))) * J =
      C ((k+1 : ℕ) : R) * ((X ^ e * T) * (C w * (P^k * J))) := by
    rw [map_natCast]
    ring
  rw [he, integral_action w χ hw (P^k * J), integral_product χ P J hp hj,
      hpos, coeff_C_mul]
  have hq : X ^ e * T * (C w * (1 + X) ^ (k*e+M)) =
      C w * (X^e * (T * (1 + X) ^ (k*e+M))) := by ring
  rw [hq, coeff_C_mul, coeff_X_pow_mul, at_top ht hn, mul_zero, mul_zero]

/-- Here h = k+1, r = h*e+M. The tail need only be specified to order r-e. -/
theorem peak (w : R) (χ : R →+* R)
    (hs : w^2 = 0) (hw : ∀ x, w * x = w * χ x)
    {P J T : R[X]} {b : R} {e M k : ℕ}
    (dp : P.natDegree ≤ e) (dj : J.natDegree ≤ M)
    (hp : P.map χ = (1 + X) ^ e) (hj : J.map χ = (1 + X) ^ M)
    (ht : SignedTail T b (k*e+M)) (hn : 2 ≤ k*e+M) :
    ((P + C w * (X^e * T))^(k+1) * J).coeff ((k+1)*e+M) =
      P.coeff e ^ (k+1) * J.coeff M := by
  rw [first_order P _ (constant_square w hs _) k, add_mul, coeff_add,
      only_peak P J dp dj, inserted_tail w χ hw hp hj ht hn, add_zero]

end AbelVolume
