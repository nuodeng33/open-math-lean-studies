import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Order.Group.Abs

namespace TermLevel

theorem maxabs (x y : ℤ) (h : x ≤ y) :
    max |x| |y| = max (-x) y := by
  simp only [abs_eq_max_neg]
  omega

theorem joint (z : ℤ) (u v : ℕ) :
    max |z-2*v| |z+2*u| = (u:ℤ)+v+|z+u-v| := by
  rw [maxabs (z-2*v) (z+2*u) (by omega),abs_eq_max_neg]
  omega

theorem width (z : ℤ) (u : ℕ) :
    max |z| |z+2*u| = (u:ℤ)+|z+u| := by simpa using joint z u 0

theorem small (z : ℤ) : max |z| |z+2| = 1+|z+1| := by simpa using width z 1

theorem square (z : ℤ) : max |z| |z+4| = 2+|z+2| := by simpa using width z 2

theorem opposed (z : ℤ) : max |z-2| |z+2| = 2+|z| := by simpa using joint z 1 1

end TermLevel
