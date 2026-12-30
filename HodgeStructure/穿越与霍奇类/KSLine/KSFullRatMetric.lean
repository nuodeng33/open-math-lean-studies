import KSFullRatCovariance

namespace KSGram
open KSFull KSClifford KSTorus
open scoped Matrix Manifold ContDiff
noncomputable section

def hermLog (P : M32) (X : M ℝ) (z : P.Space) : ℝ :=
  -Real.pi * read₂ X (P.tangent *ᵥ P.home.symm z) (P.home.symm z)

def hNorm (P : M32) (X : M ℝ) (z : P.Space) (w : ℂ) :=
  Real.exp (hermLog P X z) * ‖w‖^2

theorem hNormPositive (P : M32) (X : M ℝ) (z : P.Space) {w : ℂ} (e : w ≠ 0) :
    0 < hNorm P X z w :=
  mul_pos (Real.exp_pos _) (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr e))

theorem normIncrement {P : M32} {Z : KSFull.Mat} (h : atPoint P (overR Z))
    (a : Lattice) (z : P.Space) :
    hermLog P (overR Z) (z+deck P a) + 2 * (exponent P Z a z * omega2).re =
    hermLog P (overR Z) z := by
  have k := selfAdjoint h (P.home.symm (deck P a)) (P.home.symm z)
  unfold read₂ at k
  simp only [hermLog,exponent,omega2,helix,read₂,P.inverseAddition,Matrix.mulVec_add,
     add_dotProduct,dotProduct_add,k]
  simp [Complex.mul_re,Complex.div_ofNat_im]
  ring

theorem normRespects {P : M32} {Z : KSFull.Mat} (h : atPoint P (overR Z))
    (a : Lattice) (z : P.Space) (w : ℂ) :
    hNorm P (overR Z) (z+deck P a) (factor P Z a z * w) =
    hNorm P (overR Z) z w := by
  rw [hNorm,hNorm,norm_mul,mul_pow,factor,Complex.norm_exp,←Real.exp_natCast_mul,
      ←mul_assoc,←Real.exp_add,Nat.cast_ofNat,normIncrement h]

theorem normTransition {P : M32} {Z : KSFull.Mat} (h : atPoint P (overR Z))
    (i j : Base) {x : Base} (e : x ∈ overlap P i j) (w : ℂ) :
    hNorm P (overR Z) (P.chart j x) ((holLine h).coordChange i j x w) =
       hNorm P (overR Z) (P.chart i x) w := by
  have k := normRespects h (shift P i j x) (P.chart i x) w
  rw [shiftChart P i j e,add_sub_cancel] at k
  exact k

end
end KSGram
