import Mathlib.Tactic

namespace MF25.ACriticalIndex

theorem quadratic_value (d y : ℝ) (hd : d ≠ 0) (he : d + 2*y = 0) :
    (-y/(2*d))^2 - (-y/(2*d)) + 1/8 = -1/16 := by
  have hr : -y/(2*d) = 1/4 := by
    rw [div_eq_iff (mul_ne_zero two_ne_zero hd)]
    linear_combination -he/2
  rw [hr]
  norm_num

theorem index_bound (n u v r t W : ℤ) (hn : 0 ≤ n)
    (hu : u ∈ ({-1, 1} : Set ℤ)) (hv : v ∈ ({0, 1} : Set ℤ))
    (hr : r = 3 + u*v) (ht : t = -2 + (2-n)) (hw : W = t-r) :
    W = -3-n-u*v ∧ W ≤ -2-n ∧ 2+n ≤ |W| := by
  have huv : -1 ≤ u*v := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> norm_num
  have hw' : W ≤ -2-n := by omega
  rw [abs_of_nonpos (show W ≤ 0 by omega)]
  omega

theorem orientation (A z c g τ : ℝ) (hg : g ≠ 0) (hz : 0 < z^2) (hc : c = 4*τ/g) :
    0 < c*z^2*g*A ↔ 0 < τ*A := by
  have he : c*z^2*g*A = (4*z^2)*(τ*A) := by
    rw [hc]
    field_simp
  rw [he, mul_pos_iff_of_pos_left (mul_pos (by norm_num : (0 : ℝ) < 4) hz)]

theorem positive_ratio (s t K : ℝ) (hs : 0 < s) (ht : 0 < t) (hk : K ≠ 0) :
    0 < (K^2*s)/(2*t) := by
  positivity

#print axioms quadratic_value
#print axioms index_bound
#print axioms orientation
#print axioms positive_ratio

end MF25.ACriticalIndex
