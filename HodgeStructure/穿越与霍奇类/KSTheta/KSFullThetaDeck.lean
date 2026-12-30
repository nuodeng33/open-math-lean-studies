import KSFullThetaPeriod

namespace KSSeed
open Complex Finset
open scoped Matrix ContDiff
noncomputable section

abbrev Period := (ℤ × ℤ) × (ℤ × ℤ)
abbrev Pair := ℂ × ℂ

def displacement (a : Period) : Pair :=
  (a.1.1 + a.1.2*I,a.2.1+a.2.2*I)

def divide (a : Period) (x : Pair) := phase a.2.2 x.2 / phase a.1.2 x.1

def step (a : Period) (x : Pair) : R2 :=
   !![1,theta x.1 * ladder a.2.2 x.2;0,divide a x]

theorem displace (a b : Period) :
    displacement (a+b) = displacement a + displacement b := by
  ext <;> simp [displacement] <;> ring

theorem thetaReal (n : ℤ) (z : ℂ) : theta (z+n) = theta z := by
  have q : Function.Periodic theta 1 := thetaPeriod
  simpa only [zsmul_eq_mul,mul_one] using q.zsmul n z

theorem stepPlus (a b : Period) (x : Pair) :
    step (a+b) x = step a (x+displacement b) * step b x := by
  have extend (z : ℂ) (u v : ℤ) : z + (u+v*I) = z+v*I+u := by ring
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [step,divide,Matrix.mul_apply,Fin.sum_univ_two,displacement,extend,thetaReal,
      phasePeriod,ladderPeriod,shiftGeneral,ladderAdd,phaseAdd]
  all_goals
    field_simp [unit]

theorem stepZero (x : Pair) : step 0 x = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
   simp [step,divide,phaseZero,ladderZero]

theorem stepInvertible (a : Period) (x : Pair) : IsUnit (step a x) := by
  rw [Matrix.isUnit_iff_isUnit_det,step,Matrix.det_fin_two]
  simp [divide,isUnit_iff_ne_zero,unit]

theorem phaseAnalytic (n : ℤ) : ContDiff ℂ ω (phase n) := by
  unfold phase
  fun_prop

theorem ladderAnalytic (n : ℤ) : ContDiff ℂ ω (ladder n) := by
  cases n
  · exact ContDiff.sum fun j _ => phaseAnalytic _
  exact (ContDiff.sum (fun j _ => phaseAnalytic _)).neg

end
end KSSeed
