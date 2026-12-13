import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace MF25.AIndexLines

variable {G H g0 h0 w q R5 R6 M δ : ℝ}

/-- The R6 terms cancel for every q, including q = w/(2*τ). -/
theorem cancel_R6 (hg : G = g0 - q*R6) (hh : H = h0 - q*R5 - w*q*R6/2) :
    4*H - 2*w*G = 4*h0 - 2*w*g0 - 4*q*R5 := by
  rw [hg, hh]
  ring

def D (w G H : ℝ) := 3*(4*H - 2*w*G)^2 - 50*(w*G)^2

theorem factorization (hg : G = g0 - q*R6) (hh : H = h0 - q*R5 - w*q*R6/2) :
    D w G H =
      (3*(4*h0 - 2*w*g0 - 4*q*R5) - 5*Real.sqrt 6*w*G) *
      (3*(4*h0 - 2*w*g0 - 4*q*R5) + 5*Real.sqrt 6*w*G)/3 := by
  rw [D, cancel_R6 hg hh]
  have hs : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  linear_combination 25*(w*G)^2*hs/3

/-- Along R6 = M and R5 = δ*M, the expansion displays all three coefficients. -/
theorem line_expansion (hg : G = g0 - q*M) (hh : H = h0 - q*(δ*M) - w*q*M/2) :
    D w G H = D w g0 h0 +
      q*(100*w^2*g0 - 24*δ*(4*h0 - 2*w*g0))*M +
      q^2*(48*δ^2 - 50*w^2)*M^2 := by
  rw [D, cancel_R6 hg hh, hg, D]
  ring

theorem coefficient_positive (hw : -3/10 < w) (hw0 : w < 0)
    (hd : 1/3 ≤ δ) (hq : q ≠ 0) : 0 < q^2*(48*δ^2 - 50*w^2) := by
  apply mul_pos (sq_pos_of_ne_zero hq)
  have hw2 := mul_pos (sub_pos.mpr hw) (sub_pos.mpr (show w < 3/10 by linarith))
  have hd2 := mul_nonneg (sub_nonneg.mpr hd) (show 0 ≤ δ+1/3 by linarith)
  linarith

theorem coefficient_negative (hw : w < 0) (hq : q ≠ 0) :
    q^2*(48*(0 : ℝ)^2 - 50*w^2) < 0 := by
  apply mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hq)
  linarith [sq_pos_of_ne_zero hw.ne]

#print axioms cancel_R6
#print axioms factorization
#print axioms line_expansion
#print axioms coefficient_positive
#print axioms coefficient_negative

end MF25.AIndexLines
