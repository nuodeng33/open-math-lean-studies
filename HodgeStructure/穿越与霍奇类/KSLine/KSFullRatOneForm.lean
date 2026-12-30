import KSFullRatLive

namespace KSGram
open KSFull KSClifford KSTorus
open scoped Matrix Manifold ContDiff
noncomputable section

abbrev ComplexOne (P : M32) := ContinuousAlternatingMap ℝ P.Space ℂ (Fin 1)

theorem helixRightReal (P : M32) (X : M ℝ) (r : ℝ) (u v : P.Space) :
    helix P X u (r • v) = (r:ℂ) * helix P X u v := by
  have a : P.home.symm (r • v) = r • P.home.symm v := P.realModel.symm.map_smul _ _
  rw [helix,helix,a]
  simp only [read₂,Matrix.mulVec_smul,dotProduct_smul,smul_eq_mul,Complex.ofReal_mul]
  ring

def handle (P : M32) (X : M ℝ) (z : P.Space) : P.Space →L[ℝ] ℂ :=
  (-omega2/2:ℂ) • ((helixLinear P X z).toContinuousLinearMap.restrictScalars ℝ)

theorem handleAt (P : M32) (X : M ℝ) (v z : P.Space) :
    handle P X z v = -omega2/2 * helix P X v z := rfl

def connectionMap (P : M32) (X : M ℝ) : P.Space →ₗ[ℝ] ComplexOne P where
  toFun z := ContinuousAlternatingMap.ofSubsingleton ℝ P.Space ℂ (0:Fin 1) (handle P X z)
  map_add' z w := by
    apply ContinuousAlternatingMap.ext
    intro v
    change handle P X (z+w) (v 0) = handle P X z (v 0) + handle P X w (v 0)
    rw [handleAt,helixRight,mul_add,handleAt,handleAt]
  map_smul' r z := by
    apply ContinuousAlternatingMap.ext
    intro v
    change handle P X (r • z) (v 0) = r • handle P X z (v 0)
    rw [handleAt,handleAt,helixRightReal,Complex.real_smul,mul_left_comm]

def connection (P : M32) (X : M ℝ) : P.Space →L[ℝ] ComplexOne P where
  toLinearMap := connectionMap P X
  cont := by
    exact LinearMap.continuous_of_finiteDimensional (𝕜:=ℝ) (E:=P.Space) (F':=ComplexOne P)
      (connectionMap P X)

theorem connAt (P : M32) (X : M ℝ) (v : Fin 1 → P.Space) (z : P.Space) :
    connection P X z v = -omega2/2 * helix P X (v 0) z := rfl

theorem curvature {P : M32} {X : M ℝ} (h : atPoint P X) (z : P.Space) (v : Fin 2 → P.Space) :
    extDeriv (connection P X) z v = omega2 *
      Complex.ofReal (read₂ X (P.home.symm (v 0)) (P.home.symm (v 1))) := by
  have b : fderiv ℝ (connection P X) z = connection P X := by
    exact (ContinuousLinearMap.hasFDerivAt (𝕜:=ℝ) (E:=P.Space) (F:=ComplexOne P)
      (connection P X) (x:=z)).fderiv
  rw [extDeriv,b,
      ContinuousAlternatingMap.alternatizeUncurryFin_apply,Fin.sum_univ_two,
      connAt,connAt]
  change (-1 : ℤ) ^ 0 • (-omega2 / 2 * helix P X (v 1) (v 0)) +
         (-1 : ℤ) ^ 1 • (-omega2 / 2 * helix P X (v 0) (v 1)) = _
  rw [pow_zero,pow_one,one_smul,neg_one_smul]
  linear_combination omega2 / 2 * helixSwap h (v 0) (v 1)

end
end KSGram
