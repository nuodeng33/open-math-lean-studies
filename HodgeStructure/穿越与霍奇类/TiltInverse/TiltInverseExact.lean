import TiltInverseTriple

namespace TiltInverse

open LinearMap

theorem boundary_ineq {x y : ℚ} {a b : ℕ}
    (ha : 0 < a) (hb : 0 < b)
    (hx : 1+(a : ℚ)*2 ≤ |x|) (hy : 3 ≤ |y|)
    (h : (b : ℚ)*y*(x-1) = (a : ℚ)*(y-1)) : False := by
  have hx' : (a : ℚ)*2 ≤ |x-1| := by
    have ht := abs_add_le (x-1) 1
    rw [sub_add_cancel,abs_one] at ht
    linarith
  have hy' : |y-1| ≤ |y|+1 := by simpa using (abs_sub _ _ : |y-1| ≤ |y|+|1|)
  have hb' : (1 : ℚ) ≤ b := by exact_mod_cast hb
  have ha' : (0 : ℚ) < a := by exact_mod_cast ha
  have hi := congrArg abs h
  simp only [abs_mul, Nat.abs_cast] at hi
  have lo : (1 : ℚ) * |y| * ((a : ℚ)*2) ≤ (b : ℚ) * |y| * |x-1| :=
    mul_le_mul (mul_le_mul_of_nonneg_right hb' (abs_nonneg y)) hx' (by positivity)
      (by positivity)
  have hi' := mul_le_mul_of_nonneg_left hy' ha'.le
  have hs := mul_lt_mul_of_pos_left (show 1 < |y| by linarith) ha'
  linarith

end TiltInverse
