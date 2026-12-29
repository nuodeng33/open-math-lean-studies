import KumDual

namespace KumData.Orbit
open Finset
noncomputable section
variable {a b c d : ℝ} {μ v : Lab → ℝ} {p : Lab → Pt → ℝ}

def score (a b c d : ℝ) (μ v : Lab → ℝ) (p : Lab → Pt → ℝ) :=
  ∑ l, μ l * (v l * (5*a/3) + ∑ i, p l i * dual l b c d i)

theorem project (h : UnitSpin a b c d μ v p) (i : Pt) :
    ∑ l, μ l * (p l i * dual l b c d i) =
    ∑ j, coef i j b c d * control i j b c d := by
  simp only [linrow,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [← h.2.2 i j,mul_sum]
  apply sum_congr rfl
  intro l _
  ring

theorem evalScore (h : UnitSpin a b c d μ v p) :
    score a b c d μ v p =
       (25*a/9)*a + ∑ i, ∑ j, coef i j b c d * control i j b c d := by
  unfold score
  simp only [mul_add,sum_add_distrib]
  congr 1
  · conv_rhs => rhs; rw [← h.2.1]
    rw [mul_sum]
    apply sum_congr rfl
    intro l _
    ring
  · simp only [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => project h i

theorem exactScore (h : UnitSpin a b c d μ v p) :
    score a b c d μ v p = radius a b c d := by
  rw [evalScore h, ← evalScore (plan a b c d)]
  have h₁ (l : Lab) :
      5*a/3 * (5*a/3) + (∑ i, dual l b c d i * dual l b c d i) = radius a b c d := by
    simpa only [sq] using length l a b c d
  simp only [score,h₁,sum_const,card_univ,Fintype.card_fin,Lab,nsmul_eq_mul]
  norm_num
  ring

end
end KumData.Orbit
