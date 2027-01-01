import TiltInverseExact

namespace TiltInverse

open LinearMap

theorem third_raw {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    coeff (-3) (a+b) a ≠ 0 := by
  intro h
  apply boundary_ineq ha hb _ _ (if_zero q_three.1 (different q_three) ha h)
  · rw [abs_pow,abs_neg,abs_of_pos (by norm_num : (0:ℚ)<3)]
    exact triple_size ha
  rw [abs_pow,abs_neg,abs_of_pos (by norm_num : (0:ℚ)<3)]
  have h' : (1 : ℚ) ≤ b := by exact_mod_cast hb
  linarith only [triple_size hb,h']

theorem every_step {n i : ℕ} (hi : 0 < i) (hn : i < n) :
    coeff (-3) n i ≠ 0 := by
  have h := third_raw hi (show 0 < n-i by omega)
  rwa [Nat.add_sub_of_le hn.le] at h

theorem two_fails : coeff (-2) 3 2 = 0 := by norm_num [coeff,top,bottom]

end TiltInverse
