import WcWeyl

noncomputable section
namespace WeightCircle.Row
variable (X : Row)

def cost := X.total^2/X.budget
def extra := X.total/(2*X.a)

theorem drift :
    X.total/2 + X.cost + X.extra ≤ X.after.trace2 - X.before.trace2 := by
  rw [after,before,log2,log2,← sub_div,← rise]
  apply le_of_mul_le_mul_left _ X.big
  have hg : 0 < X.g := by linarith [X.rank]
  have ha : 0 < X.a := by linarith [X.high]
  calc
    _ = X.total^2+X.g*(X.g+1)*X.total := by
      unfold cost extra budget
      field_simp
      unfold a
      ring
    _ ≤ X.g*X.rise := X.riseBound
    _ = _ := by
      unfold budget
      field_simp

theorem mild : 0 ≤ X.extra :=
  div_nonneg X.nonneg (by linarith [X.high])

theorem pair (Y : Row) :
    0 ≤ X.cost*Y.budget+Y.cost*X.budget - 2*X.total*Y.total := by
  have hx := X.big
  have hy := Y.big
  unfold cost
  field_simp
  linarith only [sq_nonneg (X.total*Y.budget-Y.total*X.budget)]

end WeightCircle.Row
