import KSFullSmoothSplice

namespace KSSmooth
open Complex KSSeed
open scoped Matrix ContDiff
noncomputable section

def weightBase (z : ℂ) := Complex.exp (Real.pi*(z.im:ℂ)^2)
def spinBase (n : ℤ) (z : ℂ) := Complex.exp (-KSDegree.c*n*z.re)

theorem weightUnit (z : ℂ) : weightBase z ≠ 0 := Complex.exp_ne_zero _

theorem weightSmooth : ContDiff ℝ ∞ weightBase := by
  exact (contDiff_const.mul ((Complex.ofRealCLM.contDiff.comp Complex.imCLM.contDiff).pow 2)).cexp

theorem spinLength (n : ℤ) (z : ℂ) : ‖spinBase n z‖=1 := by
  simp [spinBase,KSDegree.c,Complex.norm_exp,Complex.mul_re,Complex.mul_im]

theorem spinSmooth (n : ℤ) : ContDiff ℝ ∞ (spinBase n) := by
  exact (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp Complex.reCLM.contDiff)).cexp

theorem periodWeight (z : ℂ) (m n : ℤ) :
    phase n z * weightBase z = weightBase (z+(m+n*I)) * spinBase n z := by
  rw [phase,weightBase,weightBase,spinBase,←Complex.exp_add,←Complex.exp_add]
  congr 1
  apply Complex.ext <;>
    simp [Complex.mul_re,Complex.mul_im,KSDegree.c,pow_two] <;> ring

def height (x : Pair) := weightBase x.2 / weightBase x.1
def rotation (a : Period) (x : Pair) := spinBase a.2.2 x.2 / spinBase a.1.2 x.1

theorem heightUnit (x : Pair) : height x ≠ 0 := div_ne_zero (weightUnit _) (weightUnit _)

theorem heightSmooth : ContDiff ℝ ∞ height := by
  unfold height
  simp only [div_eq_mul_inv]
  exact (weightSmooth.comp contDiff_snd).mul ((weightSmooth.comp contDiff_fst).inv (fun _ => weightUnit _))

theorem rotationUnit (a : Period) (x : Pair) : ‖rotation a x‖=1 := by
  simp [rotation,spinLength]

theorem rotationSmooth (a : Period) : ContDiff ℝ ∞ (rotation a) := by
  unfold rotation
  simp only [div_eq_mul_inv]
  exact ((spinSmooth a.2.2).comp contDiff_snd).mul (((spinSmooth a.1.2).comp contDiff_fst).inv
    (fun _ => Complex.exp_ne_zero _))

theorem ratioLaw (a : Period) (x : Pair) :
    divide a x * height x = height (x+displacement a)*rotation a x := by
  rw [divide,height,height,rotation,div_mul_div_comm,div_mul_div_comm,
    periodWeight _ a.2.1,periodWeight _ a.1.1]
  rfl

def diag (u v : ℂ) : R2 := !![u,0;0,v]

theorem diagProd (u v w z : ℂ) : diag u v * diag w z = diag (u*w) (v*z) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diag,Matrix.mul_apply,Fin.sum_univ_two]

theorem diagScale (r u v : ℂ) : r • diag u v = diag (r*u) (r*v) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diag]

theorem diagDet (u v : ℂ) : (diag u v).det = u*v := by simp [diag,Matrix.det_fin_two]

theorem diagSmooth {g h : Pair → ℂ} (a : ContDiff ℝ ∞ g) (b : ContDiff ℝ ∞ h) :
    regular (fun z => diag (g z) (h z)) := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [diag]
  · exact a
  · exact contDiff_const
  · exact contDiff_const
  exact b

theorem diagStar (u v : ℂ) : (diag u v)ᴴ = diag (star u) (star v) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diag]

theorem diagOne : diag 1 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diag]

theorem diagUnit {u v : ℂ} (h : ‖u‖ = 1) (k : ‖v‖ = 1) :
    (diag u v)ᴴ * diag u v = 1 := by
  rw [diagStar,diagProd]
  have m {z : ℂ} (a : ‖z‖=1) : star z*z=1 := by
    rw [Complex.star_def,mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,a]
    norm_num
  rw [m h,m k,diagOne]

end
end KSSmooth