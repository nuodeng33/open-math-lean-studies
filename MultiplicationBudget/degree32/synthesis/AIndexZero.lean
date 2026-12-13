import Mathlib.Data.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace MF25.AIndexZero

variable {w h10 h11 z b0 b2 h : ℝ}

theorem index_identity (hz : z*w = -1) (hb0 : b0 = 4*z*h11 + 2*h10)
    (hb2 : b2 = -10*h10) (hh : h*b2 = 2*b0) :
    (25*w^2*h10^2)*(3*h^2-2) = 3*(4*h11-2*w*h10)^2 - 50*w^2*h10^2 := by
  have he : 5*w*h10*h = 4*h11 - 2*w*h10 := by
    linear_combination w*h*hb2/2 - w*hh/2 - w*hb0 - 4*h11*hz
  rw [← he]
  ring

theorem positive_iff (hw : w ≠ 0) (hn : h10 ≠ 0)
    (hz : z*w = -1) (hb0 : b0 = 4*z*h11 + 2*h10)
    (hb2 : b2 = -10*h10) (hh : h*b2 = 2*b0) :
    0 < 3*h^2-2 ↔ 0 < 3*(4*h11-2*w*h10)^2 - 50*w^2*h10^2 := by
  have hp : 0 < 25*w^2*h10^2 :=
    mul_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero hw)) (sq_pos_of_ne_zero hn)
  rw [← index_identity hz hb0 hb2 hh, mul_pos_iff_of_pos_left hp]

theorem index_zero {I : ℤ}
    (he : 2*I = 21-1+2*(-1)-5-4+2*0+(-1)+0+2*(2-1-4)+2*(-1)) : I = 0 := by
  omega

#print axioms index_identity
#print axioms positive_iff
#print axioms index_zero

end MF25.AIndexZero
