import KSFullRatUpper

namespace KSGram
open KSFull KSClifford KSTorus
open scoped Matrix ComplexConjugate ContDiff
noncomputable section

def helix (P : M32) (X : M ℝ) (v w : P.Space) : ℂ :=
  Complex.ofReal (read₂ X (P.home.symm v) (P.home.symm w)) -
    Complex.I * Complex.ofReal (read₂ X (P.tangent *ᵥ P.home.symm v) (P.home.symm w))

variable {P : M32} {X : M ℝ}

theorem helixAdd (P : M32) (X : M ℝ) (u v w : P.Space) :
    helix P X (u+v) w = helix P X u w + helix P X v w := by
  simp only [helix,P.inverseAddition,Matrix.mulVec_add,read₂,add_dotProduct,Complex.ofReal_add]
  ring

theorem helixRight (P : M32) (X : M ℝ) (u v w : P.Space) :
    helix P X u (v+w) = helix P X u v + helix P X u w := by
  simp only [helix,P.inverseAddition,Matrix.mulVec_add,read₂,dotProduct_add,Complex.ofReal_add]
  ring

theorem helixScalar (P : M32) (X : M ℝ) (a : ℂ) (u v : P.Space) :
    helix P X (a • u) v = a * helix P X u v := by
  simp only [helix,P.inverseScale,Mark.act,Matrix.mulVec_add,Matrix.mulVec_smul,
    P.tangentTwice,read₂,add_dotProduct,smul_dotProduct,neg_dotProduct,smul_eq_mul,
    Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_neg]
  apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]
  ring

def helixLinear (P : M32) (X : M ℝ) (v : P.Space) : P.Space →ₗ[ℂ] ℂ where
  toFun z := helix P X z v
  map_add' a b := helixAdd P X a b _
  map_smul' c a := helixScalar P X c a _

theorem helixAnalytic (P : M32) (X : M ℝ) (v : P.Space) :
    ContDiff ℂ ω (fun z => helix P X z v) :=
  (helixLinear P X v).toContinuousLinearMap.contDiff

theorem selfAdjoint (h : atPoint P X) (x y : C → ℝ) :
    read₂ X (P.tangent *ᵥ x) y = read₂ X (P.tangent *ᵥ y) x := by
  have e := eq_neg_of_add_eq_zero_left ((invariantIff P.complex).mpr h.2)
  have k : read₂ X (P.tangent *ᵥ x) y = -read₂ X x (P.tangent *ᵥ y) := by
    rw [read₂,read₂,Mark.tangent,Matrix.mulVec_transpose,←Matrix.dotProduct_mulVec x,
        Matrix.mulVec_mulVec,Matrix.mulVec_mulVec]
    rw [e,Matrix.neg_mulVec,dotProduct_neg]
  rw [k,skewRead h.1 x,neg_neg]

theorem helixSwap (h : atPoint P X) (v w : P.Space) :
    helix P X v w - helix P X w v = 2 * Complex.ofReal (read₂ X (P.home.symm v) (P.home.symm w)) := by
  rw [helix,helix,selfAdjoint h (P.home.symm w),skewRead h.1 (P.home.symm w),Complex.ofReal_neg]
  ring

end
end KSGram
