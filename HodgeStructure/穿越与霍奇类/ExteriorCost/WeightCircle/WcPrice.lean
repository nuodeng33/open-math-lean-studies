import WcInput

noncomputable section
namespace WeightCircle

variable {ι κ : Type} [Fintype ι] [Fintype κ]
variable (X : ι → Row) (p v : κ → ℝ)

theorem positive (h : 0 < length X) (t : Match X p v) :
    0 < moment p v 2 := by
  have w := wide X h
  have b := bill X h
  rw [chart2 X p v t] at b
  apply pos_of_mul_pos_left _ w.le
  exact lt_trans (by positivity) b

theorem kappa (h : 0 < length X) (t : Match X p v) :
    moment p v 2 ≤ 12 * mean p v ^ 2 := by
  have c := holder p v t.mass t.abs (positive X p v h t)
  have d := mul_le_mul_of_nonneg_left (chart4 X p v t) (sq_nonneg (moment p v 1))
  apply le_of_mul_le_mul_right _ (pow_pos (positive X p v h t) 2)
  unfold mean
  linarith only [c,d]

theorem weight (h : 0 < length X) (t : Match X p v) :
    length X * width X + 4 * length X ^ 2 < 12 * mean p v ^ 2 * width X := by
  have b := bill X h
  rw [chart2 X p v t] at b
  exact b.trans_le (mul_le_mul_of_nonneg_right (kappa X p v h t) (wide X h).le)

end WeightCircle
