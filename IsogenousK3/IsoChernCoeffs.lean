import TridentSynthesis
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.Algebra.Rat

/-! The ordinary Chern character is a ring map with a formal variable
recording codimension. The product formulas below are coefficient theorems. -/

namespace IsoChern

variable {K B : Type*} [CommRing K] [CommRing B]

noncomputable def component (t : K →+* PowerSeries B) (n : ℕ) : K →+ B :=
  (PowerSeries.coeff n).toAddMonoidHom.comp t.toAddMonoidHom

section
variable (t : K →+* PowerSeries B) (x y : K)

theorem mul0 :
    component t 0 (x*y) = component t 0 x * component t 0 y := by
  simp [component]

theorem mul1 :
    component t 1 (x*y) =
      component t 0 x * component t 1 y + component t 1 x * component t 0 y := by
  simp [component, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ]

theorem mul2 :
    component t 2 (x*y) =
      component t 0 x * component t 2 y + component t 1 x * component t 1 y +
      component t 2 x * component t 0 y := by
  simp [component, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ]

theorem mul3 :
    component t 3 (x*y) =
      component t 0 x * component t 3 y + component t 1 x * component t 2 y +
      component t 2 x * component t 1 y + component t 3 x * component t 0 y := by
  simp [component, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ]

end

variable [Algebra ℚ B]

theorem clear_rank {r : ℚ} (hr : r ≠ 0) (x y : B)
    (h : x * algebraMap ℚ B r = y) : x = y * algebraMap ℚ B r⁻¹ := by
  rw [← h, mul_assoc, ← map_mul, mul_inv_cancel₀ hr, map_one, mul_one]

theorem self_neg_zero {x : B} (h : x = -x) : x = 0 := by
  have hx : x * algebraMap ℚ B 2 = 0 := by
    rw [map_ofNat, mul_two]
    exact add_eq_zero_iff_eq_neg.mpr h
  rw [clear_rank (by decide : (2 : ℚ) ≠ 0) x 0 hx, zero_mul]

/-- For a product identity X H = U Vᵛ, with U and V of rank zero,
this gives the complete anchored expansion in codimensions 0 through 3.
No inverse of a total or truncated power series is assumed. -/
theorem anchored_coefficients (t : K →+* PowerSeries B) (d : K →+* K)
    (sign : ∀ n y, component t n (d y) = (-1)^n * component t n y)
    {x h u v : K} {r : ℚ} (hr : r ≠ 0)
    (identity : x*h = u*d v) (self : d h = h)
    (rk : component t 0 h = algebraMap ℚ B r)
    (ru : component t 0 u = 0) (rv : component t 0 v = 0) :
    component t 0 x = 0 ∧ component t 1 x = 0 ∧
    component t 2 x = component t 1 u * (-component t 1 v) * algebraMap ℚ B r⁻¹ ∧
    component t 3 x * algebraMap ℚ B r =
      component t 2 u * (-component t 1 v) + component t 1 u * component t 2 v := by
  have c1 : component t 1 h = 0 := by
    apply self_neg_zero
    simpa only [self, pow_one, neg_one_mul] using sign 1 h
  have c0x : component t 0 x = 0 := by
    have eq := congrArg (component t 0) identity
    rw [mul0, mul0, rk, ru, zero_mul] at eq
    rw [clear_rank hr _ _ eq, zero_mul]
  have c1x : component t 1 x = 0 := by
    have eq := congrArg (component t 1) identity
    simp only [mul1, rk, c0x, ru, sign, rv, zero_mul, mul_zero, zero_add] at eq
    rw [clear_rank hr _ _ eq, zero_mul]
  refine ⟨c0x, c1x, clear_rank hr _ _ ?_, ?_⟩
  · have eq := congrArg (component t 2) identity
    simpa only [mul2, rk, c0x, c1x, ru, sign, rv, zero_mul, mul_zero, zero_add,
      add_zero, pow_one, neg_one_mul] using eq
  · have eq := congrArg (component t 3) identity
    rw [add_comm]
    simpa only [mul3, rk, c0x, c1x, c1, ru, sign, rv, zero_mul, mul_zero,
      zero_add, add_zero, pow_one, neg_one_mul, neg_sq, one_pow, one_mul] using eq

end IsoChern
