import TrioCore
namespace TrioCost
open TrioCore

theorem sandwich {d : ℤ} (hd : 3 ≤ d) (v : Row) :
    d^2*(|v.a|+|v.b|+|v.c|+|v.e|) ≤ cost d v ∧
    cost d v ≤ 12*d^2*(|v.a|+|v.b|+|v.c|+|v.e|) := by
  have h0 := bounds d 0 hd (by omega) (by omega)
  rw [add_zero] at h0
  have h1 := bounds d 1 hd (by omega) (by omega)
  have h2 := bounds d 2 hd (by omega) (by omega)
  have h3 := bounds d 3 hd (by omega) (by omega)
  unfold cost
  constructor
  · simp only [mul_add]
    exact add_le_add (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_right h0.1 (abs_nonneg _))
      (mul_le_mul_of_nonneg_right h1.1 (abs_nonneg _)))
      (mul_le_mul_of_nonneg_right h2.1 (abs_nonneg _)))
      (mul_le_mul_of_nonneg_right h3.1 (abs_nonneg _))
  · simp only [mul_add]
    exact add_le_add (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_right h0.2 (abs_nonneg _))
      (mul_le_mul_of_nonneg_right h1.2 (abs_nonneg _)))
      (mul_le_mul_of_nonneg_right h2.2 (abs_nonneg _)))
      (mul_le_mul_of_nonneg_right h3.2 (abs_nonneg _))

theorem upper {d t : ℤ} {v : Row}
    (hd : 3 ≤ d) (h : small t v) : cost d v ≤ 48*d^2*t := by
  obtain ⟨a,b,c,e⟩ := h
  have hsum : |v.a|+|v.b|+|v.c|+|v.e| ≤ 4*t := by omega
  have w := mul_le_mul_of_nonneg_left hsum (show 0 ≤ 12*d^2 by nlinarith)
  linarith only [w,(sandwich hd v).2]

theorem tiny {d : ℤ} {v : Row}
    (hd : 3 ≤ d) (hc : 14*cost d v < d^3) :
    14*|v.a| < d ∧ 14*|v.b| < d ∧ 14*|v.c| < d ∧ 14*|v.e| < d := by
  have hsum : 14*(|v.a|+|v.b|+|v.c|+|v.e|) < d := by
    apply lt_of_mul_lt_mul_left _ (sq_nonneg d)
    linarith only [hc,(sandwich hd v).1]
  have := abs_nonneg v.a
  have := abs_nonneg v.b
  have := abs_nonneg v.c
  have := abs_nonneg v.e
  omega

theorem baseCost (d x : ℤ) :
    cost d (basic x) = (24*d^2+72*d+56)*|x| := by
  have u : |3*x|=3*|x| := by
    rcases le_total (0:ℤ) x with h|h
    · rw [abs_of_nonneg h, abs_of_nonneg (by omega : 0 ≤ 3*x)]
    · rw [abs_of_nonpos h,abs_of_nonpos (by omega : 3*x ≤ 0)]
      omega
  simp only [cost,rank,basic,neg_mul,abs_neg,u]
  ring

end TrioCost
