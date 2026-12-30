import KSFullRatMetric

namespace KSGram
open KSFull KSClifford KSTorus
open scoped Matrix Manifold ContDiff
noncomputable section

theorem hermSide {P : M32} {X : M ℝ} (h : atPoint P X)
    (z v : P.Space) (r : ℝ) :
    hermLog P X (z+r • v) = hermLog P X z +
      r * (2 * (handle P X z v).re) + r^2 * hermLog P X v := by
  have a : P.home.symm (r • v) = r • P.home.symm v := P.realModel.symm.map_smul _ _
  have k := selfAdjoint h (P.home.symm z) (P.home.symm v)
  unfold read₂ at k
  simp only [hermLog,P.inverseAddition,a,handleAt,helix,omega2,read₂,Matrix.mulVec_add,
    Matrix.mulVec_smul,add_dotProduct,dotProduct_add,dotProduct_smul,smul_dotProduct,
    smul_eq_mul,k]
  simp [Complex.mul_re]
  ring

theorem chernMetric {P : M32} {X : M ℝ} (h : atPoint P X) (z v : P.Space) :
    HasDerivAt (fun t : ℝ => hermLog P X (z+t • v)) (2 * (handle P X z v).re) 0 := by
  simp_rw [hermSide h]
  have a := ((hasDerivAt_id' (0:ℝ)).mul_const (2 * (handle P X z v).re)).const_add
    (hermLog P X z)
  have b := ((hasDerivAt_id' (0:ℝ)).pow 2).mul_const (hermLog P X v)
  have q := a.add b
  simp at q
  exact q

theorem typeConnection (P : M32) (X : M ℝ) (z v : P.Space) :
    handle P X z (Complex.I • v) = Complex.I * handle P X z v := by
  rw [handleAt,helixScalar,handleAt,mul_left_comm]

def normalized (P : M32) (Z : KSFull.Mat) (z : P.Space) : M ℝ :=
  Matrix.of fun i j => (extDeriv (connection P (overR Z)) z
       ![deck P (unitCoord i),deck P (unitCoord j)] / omega2).re

theorem normalize {P : M32} {Z : KSFull.Mat} (h : atPoint P (overR Z))
    (z : P.Space) : normalized P Z z = overR Z := by
  ext i j
  rw [normalized,Matrix.of_apply,curvatureEntry h,intEntry]
  simp

theorem matchPeriod {P : M32} {Z : KSFull.Mat} (h : atPoint P (overR Z))
    (z : P.Space) : normalized P Z z = periodMatrix P Z :=
  (normalize h z).trans (recovers h).symm

end
end KSGram
