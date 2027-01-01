import TiltInverseActive

namespace TiltInverse

open LinearMap

theorem fixed_recursion {n : ℕ} (hn : 0 < n) (i : ℕ) :
    coeff (-3) n (i+2)+6*coeff (-3) n (i+1)+9*coeff (-3) n i = 4 := by
  linarith only [step q_three.1 (different q_three) hn i]

theorem triple_size {a : ℕ} (ha : 0 < a) : 1+(a : ℚ)*2 ≤ (3 : ℚ)^a := by
  induction a with
  | zero => omega
  | succ a ih =>
    by_cases h : a=0
    · subst a
      norm_num
    have e := ih (Nat.pos_of_ne_zero h)
    rw [pow_succ,Nat.cast_succ]
    linarith

end TiltInverse
