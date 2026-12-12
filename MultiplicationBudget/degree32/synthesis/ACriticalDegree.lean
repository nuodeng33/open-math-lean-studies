import Mathlib.Tactic

namespace MF25.ACriticalDegree

variable {F : Type*} [Field F]

/-- The leading coefficient K may vanish when L is nonzero. -/
theorem elimination [CharZero F] (K L Y h j W : F) (hl : L ≠ 0)
    (hw : W = K*Y^2 - 2*L*Y*h + 4*L^2*j) :
    W = 0 ↔ K*(-Y/(2*L))^2 + h*(-Y/(2*L)) + j = 0 := by
  have he : W = 4*L^2*(K*(-Y/(2*L))^2 + h*(-Y/(2*L)) + j) := by
    rw [hw]
    field_simp
    ring
  have hn : 4*L^2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hl)
  rw [he, mul_eq_zero, or_iff_right hn]

theorem zero_axis (K L Y h j W : F) (hl : L = 0) (hk : K ≠ 0) (hy : Y ≠ 0)
    (hw : W = K*Y^2 - 2*L*Y*h + 4*L^2*j) : W ≠ 0 := by
  simpa [hw, hl] using mul_ne_zero hk (pow_ne_zero 2 hy)

theorem positive_quadratic (x : ℝ) : 0 < x^2 + x/2 + 1/2 := by
  nlinarith [sq_nonneg (x + 1/4)]

theorem count_77 : (12*4/12 + 22*5/11 + 63*7/9 + 6*10/6 + 3*4/6 + 2 : ℕ) = 77 := by
  decide

theorem count_722 : (64*58/8 + 24*26/4 + 2*6 + 12*5 + 6*5 : ℕ) = 722 := by
  decide

theorem count_799 : (77 + 722 : ℕ) = 799 := by decide

theorem count_2952 :
    (2*(112 + 148 + 2 + 799 + 90 + 234 + 6 + 42 + 24 + 5 + 12 + 2) : ℕ) = 2952 := by
  decide

#print axioms elimination
#print axioms zero_axis
#print axioms positive_quadratic
#print axioms count_77
#print axioms count_722
#print axioms count_799
#print axioms count_2952

end MF25.ACriticalDegree
