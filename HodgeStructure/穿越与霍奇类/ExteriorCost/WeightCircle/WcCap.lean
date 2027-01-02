import WcPrice

noncomputable section
namespace WeightCircle.Row
variable (X : Row)

def flat := ∀ i, X.w i ≤ X.total / X.g + 1

theorem limR (i : Fin X.n) : X.r i ≤ X.g := by
  unfold r g
  exact_mod_cast i.isLt

theorem limJump (f : X.flat) (i : Fin X.n) :
    X.jump i ≤ (X.a+X.total/X.g)*X.w i := by
  have h : 0 ≤ X.w i := by unfold w; positivity
  have d := mul_le_mul_of_nonneg_right (f i) h
  have e := mul_le_mul_of_nonneg_right (X.limR i) h
  rw [X.expand i,a]
  linarith only [d,e]

theorem limTrace (f : X.flat) :
    X.after.trace2-X.before.trace2 ≤ X.total + X.total^2/X.budget := by
  rw [after,before,log2,log2,← sub_div,← rise,← sum_jump]
  have d := Finset.sum_le_sum (s := Finset.univ) fun i _ => X.limJump f i
  rw [← Finset.mul_sum] at d
  have ha : 0 < X.a := by linarith [X.high]
  apply le_trans (div_le_div_of_nonneg_right d ha.le)
  have hg : 0 < X.g := by linarith [X.rank]
  apply le_of_eq
  unfold budget total
  field_simp

end WeightCircle.Row
