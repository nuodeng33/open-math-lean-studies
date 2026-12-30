import KSFullThetaTwistedBundle

namespace KSSeed
open Complex
open scoped Matrix
noncomputable section

def D (j : Bool) : R2 := !![0,signB j;star (signB j),1]
def K (j : Bool) : R2 := !![0,(2-2*I)*signB j;(2+2*I)*star (signB j),2]

def polarization : R2 := !![1,0;0,2]
def liftMatrix : R2 := !![2+2*I,0;0,2]
def degree (X : R2) := (X+polarization).det-X.det-polarization.det

theorem firstIntersection (j : Bool) :
    (D j)ᴴ = D j ∧ 2*(D j).det = -2 ∧ degree (D j) = 1 := by
  constructor
  · ext i k
    fin_cases i <;> fin_cases k <;> simp [D]
  cases j <;> norm_num [degree,D,Matrix.det_fin_two,polarization,signB,Complex.star_def]

theorem liftDegree : liftMatrix.det * star liftMatrix.det = 32 := by
  apply Complex.ext <;> simp [liftMatrix,Matrix.det_fin_two,Complex.mul_re,
     Complex.mul_im]
  norm_num

theorem liftPolar : liftMatrixᴴ * polarization * liftMatrix = (8:ℂ) • (1:R2) := by
  ext i k
  fin_cases i <;> fin_cases k <;> apply Complex.ext <;>
    simp [liftMatrix,polarization,Matrix.mul_apply,Fin.sum_univ_two,
      Complex.mul_re,Complex.mul_im] <;> norm_num

theorem secondIntersection (j : Bool) :
    liftMatrixᴴ * D j * liftMatrix = (2:ℂ) • K j ∧
    (K j)ᴴ=K j ∧ 2*(K j).det = -16 := by
  refine ⟨?_,?_,?_⟩
  · ext i k
    fin_cases i <;> fin_cases k <;> apply Complex.ext <;> simp [liftMatrix,D,K,Matrix.mul_apply,Fin.sum_univ_two,
      Complex.mul_re,Complex.mul_im] <;> ring
  · ext i k
    fin_cases i <;> fin_cases k <;> simp [K,sub_eq_add_neg]
  cases j <;> apply Complex.ext <;> norm_num [K,Matrix.det_fin_two,signB,Complex.star_def,
    Complex.mul_re,Complex.mul_im]

theorem kValue (j : Bool) (x : Pair) :
    2 * (((mid j).matrix x).2 * star (((mid j).matrix x).2) -
          ((mid j).matrix x).1 * star (((mid j).matrix x).1)) =
      star x.1 * K j 0 1 * x.2 + star x.2 * K j 1 0 * x.1 + 2*x.2 * star x.2 := by
  change 2 * ((toC (middle j)*x.1+x.2)*star (toC (middle j)*x.1+x.2) -
    (toC (middle j)*x.1)*star (toC (middle j)*x.1)) = _
  cases j <;> apply Complex.ext <;>
    simp [K,middle,toC,signB,Complex.mul_re,Complex.mul_im] <;> ring

end
end KSSeed
