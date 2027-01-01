import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Algebra.Module.End
import Mathlib.Data.Rat.Cast.Order
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

namespace TiltInverse
open LinearMap

def top (z : ℚ) (n i : ℕ) : ℚ :=
  n*z^n - ((n : ℚ)-i)*z^i*z^n - i*z^i

def bottom (z : ℚ) (n : ℕ) : ℚ := n*(1-z)*z^n

def coeff (z : ℚ) (n i : ℕ) : ℚ := top z n i / bottom z n

theorem start (z : ℚ) (n : ℕ) : coeff z n 0 = 0 := by
  simp [coeff,top]

theorem finish (z : ℚ) (n : ℕ) : coeff z n n = 0 := by
  simp [coeff,top]

theorem denom {z : ℚ} (hz : z ≠ 0) (ho : z ≠ 1) {n : ℕ} (hn : 0 < n) :
    bottom z n ≠ 0 := by
  unfold bottom
  have h₁ : 1-z ≠ 0 := sub_ne_zero.mpr ho.symm
  have h₂ : (n : ℚ) ≠ 0 := by positivity
  exact mul_ne_zero (mul_ne_zero h₂ h₁) (pow_ne_zero n hz)
end TiltInverse
