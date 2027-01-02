import WcRank

namespace WeightCircle.Row

variable (X : Row)

theorem incW : Monotone X.w := by
  intro i j h
  unfold w
  exact_mod_cast X.order h

theorem incR : Monotone X.r := by
  intro i j h
  unfold r
  exact add_le_add_left (show (i.val : ℝ) ≤ j.val by exact_mod_cast h) 1

theorem incLo : Monotone X.lo := by
  intro i j h
  exact pow_le_pow_left₀ (by unfold r; positivity) (X.incR h) _

theorem incJump : Monotone X.jump := by
  intro i j h
  rw [X.expand i,X.expand j]
  have h1 : 0 ≤ X.w i := by unfold w; positivity
  have h2 : 0 ≤ X.w j := by unfold w; positivity
  have h3 : 0 ≤ X.r i := by unfold r; positivity
  exact add_le_add (pow_le_pow_left₀ h1 (X.incW h) _) (mul_le_mul_of_nonneg_left
    (mul_le_mul (X.incW h) (X.incR h) h3 h2) (by norm_num))

theorem ordered (x y : Fin X.n → ℝ) (mx : Monotone x) (my : Monotone y) :
    (∑ i, x i)*(∑ i, y i) ≤ X.g * ∑ i, x i*y i := by
  have h := together x y (by
    intro i j
    rcases le_total i j with h|h
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (mx h)) (sub_nonpos.mpr (my h))
    · exact mul_nonneg (sub_nonneg.mpr (mx h)) (sub_nonneg.mpr (my h)))
  simpa only [Fintype.card_fin,g] using h

theorem diag (x : Fin X.n → ℝ) (mx : Monotone x) :
    (∑ i, x i)^2 ≤ X.g * ∑ i, (x i)^2 := by
  simpa only [sq] using X.ordered x x mx mx

end WeightCircle.Row
