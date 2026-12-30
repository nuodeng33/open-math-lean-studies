import KSFullSmoothMatrix

namespace KSSmooth
open Complex KSSeed
open scoped Matrix ContDiff
noncomputable section

def analytic (A : Pair → R2) : Prop := ∀ i j, ContDiff ℂ ω (fun z => A z i j)

theorem fromAnalyticOp {A : Pair → R2} (h : ContDiff ℂ ω (fun z => op (A z))) :
    analytic A := by
  intro i j
  have p := contDiff_pi.mp (h.clm_apply (contDiff_const (c:=Pi.single j (1:ℂ)))) i
  simpa only [opEval,Matrix.mulVec_single_one,Matrix.col_apply] using p

theorem analytic.real {A : Pair → R2} (h : analytic A) : regular A :=
  fun i j => ((h i j).of_le (by simp)).restrict_scalars ℝ

theorem regular.translate {A : Pair → R2} (h : regular A) (v : Pair) :
    regular (fun z => A (z+v)) := fun i j => (h i j).comp (contDiff_id.add contDiff_const)

theorem regular.sub {A B : Pair → R2} (h : regular A) (k : regular B) :
    regular (fun z => A z-B z) := fun i j => (h i j).sub (k i j)

theorem regular.add {A B : Pair → R2} (h : regular A) (k : regular B) :
    regular (fun z => A z+B z) := fun i j => (h i j).add (k i j)

theorem regular.scale {A : Pair → R2} (h : regular A) (u : ℂ) :
    regular (fun z => u • A z) := fun i j => contDiff_const.mul (h i j)

theorem regular.star {A : Pair → R2} (h : regular A) :
    regular (fun z => (A z)ᴴ) := by
  intro i j
  exact Complex.conjCLE.contDiff.comp (h j i)

theorem regular.inv {A : Pair → R2} (h : regular A) (p : ∀ z, IsUnit (A z)) :
    regular (fun z => (A z)⁻¹) := by
  have u (z : Pair) : (A z).det ≠ 0 := by
    have a := p z
    rw [Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero] at a
    exact a
  have d : ContDiff ℝ ∞ (fun z => (A z).det⁻¹) := by
    apply ContDiff.inv _ u
    simp only [Matrix.det_fin_two]
    exact ((h _ _).mul (h _ _)).sub ((h _ _).mul (h _ _))
  intro i j
  simp only [Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_apply,smul_eq_mul]
  apply d.mul
  fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two]
  · exact h _ _
  · exact (h _ _).neg
  · exact (h _ _).neg
  exact h _ _

theorem regular.derivative {A : Pair → R2} (h : regular A) (v : Pair) :
    regular (fun z => diff A z v) :=
  fun i j => ((h i j).fderiv_right (by simp)).clm_apply contDiff_const

end
end KSSmooth