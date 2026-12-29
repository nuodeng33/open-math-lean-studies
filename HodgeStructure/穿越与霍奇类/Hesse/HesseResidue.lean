import HesseMinor
import Mathlib.Tactic.FieldSimp

noncomputable section
namespace CubicChart

variable {K : Type} [Field K]

theorem squareLine (y z k i : K) (hi : i^2 = -1) :
    (d3 0 y z k)^2 / (d2 0 y z k)^3 =
      (i * d3 0 y z k / (k*z)^3)^2 := by
  rw [onLine,div_pow,mul_pow i,hi]
  rw [show (-(k*z)^2)^3 = - ((k*z)^3)^2 by ring]
  rw [div_neg,neg_one_mul,neg_div]

theorem squareConic (x y z k : K) (hd : d2 x y z k = 0)
    (hx : x ≠ 0) (ht : d3 x y z k ≠ 0) :
    -x^3 / d3 x y z k = (x^2 / j x y z k)^2 := by
  rw [div_pow, show j x y z k ^2 = -(x * d3 x y z k) by rw [onConic x y z k hd,neg_neg]]
  field_simp

theorem squareCubic (x y z k a b c d s i : K) (hi : i^2 = -1)
    (hc : d3 x y z k = 0) (hs : s*s = (matrix x y z k a b c d).det)
    (hx : x ≠ 0) (ht : s ≠ 0) :
    d2 x y z k / x^2 = (i * cross x y z k a b c / (x*s))^2 := by
  rw [div_pow,mul_pow i,hi,neg_one_mul,←onCubic x y z k a b c d s hc hs]
  field_simp


end CubicChart
