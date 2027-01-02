import WcOrdered
namespace WeightCircle.Row

variable (X : Row)

def t0 := ∑ i, X.lo i
def t1 := ∑ i, X.hi i
def v0 := ∑ i, X.lo i ^ 2
def v1 := ∑ i, X.hi i ^ 2
def rise := X.t1-X.t0
def variation := X.t1^2-X.t0^2

theorem sum_jump : ∑ i, X.jump i = X.rise := by
  simp only [jump,Finset.sum_sub_distrib,rise,t1,t0]

theorem riseBound :
    X.total^2+X.g*(X.g+1)*X.total ≤ X.g*X.rise := by
  have x := X.ordered _ _ X.incW X.incR
  have y := X.diag _ X.incW
  rw [X.twice] at x
  rw [← X.sum_jump]
  simp only [X.expand,Finset.sum_add_distrib,← Finset.mul_sum,total]
  linarith only [x,y]

theorem vBound : X.variation ≤ X.g*(X.v1-X.v0) := by
  have x := X.ordered _ _ X.incLo X.incJump
  have y := X.diag _ X.incJump
  rw [X.sum_jump] at x y
  have e : X.v1-X.v0 = 2 * (∑ i, X.lo i*X.jump i) + ∑ i, X.jump i^2 := by
    rw [v1,v0,← Finset.sum_sub_distrib,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => by unfold jump; ring)

  change X.t0 * X.rise ≤ _ at x
  rw [e,variation]
  unfold rise at x y
  linarith only [x,y]

theorem vPos : 0 ≤ X.v1-X.v0 := by
  rw [v1,v0,← Finset.sum_sub_distrib]
  apply Finset.sum_nonneg
  intro i _
  apply sub_nonneg.mpr
  apply pow_le_pow_left₀ (by unfold lo; positivity)
  unfold lo hi
  exact pow_le_pow_left₀ (by unfold r; positivity)
    (le_add_of_nonneg_left (by unfold w; positivity)) _

end WeightCircle.Row
