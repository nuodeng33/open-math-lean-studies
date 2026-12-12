import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace MF25.AOrientationDensity

variable {F : Type*} [Field F]

theorem rescale_iff {V u m : F} (hv : V ≠ 0) :
    V*u = m*V^2 ↔ u = V*m := by
  rw [show m*V^2 = V*(V*m) by ring]
  exact mul_right_inj' hv

/-- The mixed terms of the last row leave exactly four times u*w. -/
theorem jacobian_det {V m n p q u w : F} (hu : u = V*m) (hw : w = V*n) :
    Matrix.det !![V, 0, m;
                  0, V, n;
                  -2*V*(q+2*n), -2*V*(p+2*m), -2*(q*m+p*n+2*m*n)] = 4*u*w := by
  rw [Matrix.det_fin_three, hu, hw]
  simp
  ring

/-- The coordinate change absorbs the negative power into the density. -/
theorem density {ρ U Q z K t : F}
    (hr : ρ ≠ 0) (hu : U ≠ 0) (hq : Q ≠ 0)
    (hk : K = ρ^11*Q) (ht : t = ρ^3) (he : t = z*Q) :
    K^7 * ρ^(-110 : ℤ) / U = 1/(U*z^11*Q^4) := by
  have hs : z = ρ^3/Q := (eq_div_iff hq).mpr (he.symm.trans ht)
  rw [hk, hs, zpow_neg]
  rw [show (110 : ℤ) = ((110 : ℕ) : ℤ) by rfl, zpow_natCast]
  field_simp

theorem reduced_label {t z Q K₀ : F} (ht : t = z*Q) (hk : K₀ = t*Q) :
    K₀ = z*Q^2 := by
  rw [hk, ht, pow_two, mul_assoc]

#print axioms rescale_iff
#print axioms jacobian_det
#print axioms density
#print axioms reduced_label

end MF25.AOrientationDensity
