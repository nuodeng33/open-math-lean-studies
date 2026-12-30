import KSFullThetaDeck

namespace KSSeed
open Complex
open scoped Matrix ContDiff
noncomputable section

theorem phaseEven (n : ℤ) (z : ℂ) :
    phase (-n) (-z) = phase n z := by
  rw [phase,phase]
  congr 1
  push_cast
  ring

theorem ladderReflection (n : ℤ) (z : ℂ) :
    ladder (-n) (-z) + phase n z + ladder n z = 1 := by
  let f := fun k : ℤ => ladder (-k) (-z) + phase k z + ladder k z
  have recur (k : ℤ) : f (k+1) = f k := by
    have a := ladderNext (-(k+1)) (-z)
    rw [show -(k+1)+1 = -k by ring,phaseEven] at a
    simp only [f,a,ladderNext k]
    ring
  change f n = 1
  induction n using Int.induction_on with
  | zero => simp [f,ladderZero,phaseZero]
  | succ n h => rw [recur,h]
  | pred n h =>
    have q := recur (-(n:ℤ)-1)
    rw [sub_add_cancel,h] at q
    exact q.symm

theorem reverseFactor (a : Period) (x : Pair) :
    divide (-a) (-x) = divide a x := by simp [divide,phaseEven]

theorem reverseStep (a : Period) (x : Pair) :
    invert (x+displacement a).1 * step a x = step (-a) (-x) * invert x.1 := by
  have h (z : ℂ) (k n : ℤ) : theta (z + (k+n*I)) = phase n z * theta z := by
    rw [show z + (k+n*I) = z + n*I + k by ring,thetaReal,shiftGeneral]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [invert,step,Matrix.mul_apply,Fin.sum_univ_two,displacement,h,thetaEven,reverseFactor]
  rw [divide]
  have a1 := ladderReflection a.2.2 x.2
  field_simp [unit]
  linear_combination theta x.1 * a1

end
end KSSeed