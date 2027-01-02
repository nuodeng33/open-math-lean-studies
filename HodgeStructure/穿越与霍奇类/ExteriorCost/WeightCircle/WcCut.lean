import WcPrice

noncomputable section
namespace WeightCircle

theorem cut {s b W d : ℝ} (hs : 0 < s) (hb : 0 ≤ b) (hW : 0 < W) (hd : 0 < d)
    (floor : s*W + 4*s^2 < 12*b^2*W)
    (pay : 12*s*W ≤ d^2*(W+4*s)) :
    s < d*b := by
  by_contra! bad
  have z := pow_le_pow_left₀ (mul_nonneg hd.le hb) bad 2
  have a := mul_lt_mul_of_pos_left floor (sq_pos_of_pos hd)
  have c := mul_le_mul_of_nonneg_right pay hs.le
  have k := mul_le_mul_of_nonneg_right z hW.le
  linarith only [a,c,k]

variable {ι κ : Type} [Fintype ι] [Fintype κ]
variable (X : ι → Row) (p v : κ → ℝ)

theorem radius (h : 0 < length X) (t : Match X p v) (d : ℝ) (hd : 0 < d)
    (pay : 12*length X*width X ≤ d^2*(width X+4*length X)) :
    length X < d * mean p v :=
  cut h (div_nonneg (mp p v t.mass t.abs 1) (by norm_num)) (wide X h) hd
    (weight X p v h t) pay

end WeightCircle
