import KSFullSmoothSwitch

namespace KSSmooth
open Complex KSSeed
open scoped Matrix ContDiff
noncomputable section

theorem realShift (m : ℤ) (z : ℂ) : splice (z+m) = splice z := by
  obtain ⟨r,h⟩ := covers z
  have e : good r (z+m) := by simpa [good] using h
  rw [expresses e,expresses h]
  simp [strip,weight,ladderPeriod]

theorem imagShift (n : ℤ) (z : ℂ) :
    phase n z * splice (z+n*I) = splice z + ladder n z := by
  obtain ⟨r,h⟩ := covers z
  have a : (z+n*I).im + (↑(r-n):ℝ) = z.im+r := by simp
  have e : good (r-n) (z+n*I) := by simpa only [good,a] using h
  have t : weight (r-n) (z+n*I) = weight r z := by rw [weight,a];rfl
  have b := ladderAdd (r-n) n z
  have d := ladderAdd (r-n-1) n z
  rw [sub_add_cancel] at b
  rw [show r-n-1+n = r-1 by abel] at d
  rw [expresses e,expresses h,strip,strip,t,b,d]
  ring

theorem deck (a : Period) (x : Pair) :
    divide a x * (theta (x+displacement a).1 * splice (x+displacement a).2) =
      theta x.1*splice x.2 + theta x.1*ladder a.2.2 x.2 := by
  have t (z : ℂ) (u v : ℤ) : z+(u+v*I) = z+v*I+u := by ring
  simp only [displacement,Prod.fst_add,Prod.snd_add,t,realShift,thetaReal,
    shiftGeneral,divide]
  have q := imagShift a.2.2 x.2
  field_simp [KSSeed.unit]
  linear_combination theta x.1*q

def smoothFrame (x : Pair) : R2 := !![1,theta x.1*splice x.2;0,1]
def block (a : Period) (x : Pair) : R2 := !![1,0;0,divide a x]

theorem direct (a : Period) (x : Pair) :
    step a x * smoothFrame x = smoothFrame (x+displacement a) * block a x := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [smoothFrame,block,step,Matrix.mul_apply,Fin.sum_univ_two]
  exact (deck a x).symm.trans (mul_comm _ _)

theorem frameDet (x : Pair) : (smoothFrame x).det = 1 := by simp [smoothFrame,Matrix.det_fin_two]

def regular (A : Pair → R2) : Prop := ∀ i j, ContDiff ℝ ∞ (fun z => A z i j)

theorem regular.mul {A B : Pair → R2} (h : regular A) (k : regular B) :
    regular (fun z => A z*B z) := by
  intro i j
  simp only [Matrix.mul_apply,Fin.sum_univ_two]
  exact ((h i _).mul (k _ j)).add ((h i _).mul (k _ j))

theorem realSmooth : regular smoothFrame := by
  have t : ContDiff ℝ ∞ theta := (thetaEntire.contDiff (n:=∞)).restrict_scalars ℝ
  intro i j
  fin_cases i <;> fin_cases j <;> simp [smoothFrame]
  · exact contDiff_const
  · exact (t.comp contDiff_fst).mul (smooth.comp contDiff_snd)
  · exact contDiff_const
  exact contDiff_const

end
end KSSmooth