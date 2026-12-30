import KSFullThetaDivisor

namespace KSSeed
open KSTorus Complex
open scoped Matrix
noncomputable section

def Z : Matrix Four Four ℤ :=
  !![2,2,0,0;-2,2,0,0;0,0,2,0;0,0,0,2]
def inverseZ : Matrix Four Four ℤ :=
  !![1,-1,0,0;1,1,0,0;0,0,2,0;0,0,0,2]

theorem inverse :
    Z*inverseZ = (4:ℤ) • 1 ∧ inverseZ*Z = (4:ℤ) • 1 := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [Z,inverseZ,Matrix.mul_apply,Fin.sum_univ_four]

theorem commutes : R (Q Z) * P.J = P.J * R (Q Z) := by
  change R (Q Z) * left = left * R (Q Z)
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [left,Z,Matrix.mul_apply,Fin.sum_univ_four,rentry,qentry]

theorem actualIsogeny : Isogeny P P Z :=
  isogeny (n:=4) (by norm_num) inverse.1 inverse.2 commutes

theorem quotientReal (x : Four → ℝ) : quotient (pairXYZ x) = proj x := by
  have e : pairXYZ x = KSSeed.cover (P.home x) := (coordinatesHome x).symm
  rw [e]
  change P.exp (KSSeed.cover.symm (KSSeed.cover (P.home x))) = _
  rw [KSSeed.cover.symm_apply_apply,P.expHome]

theorem lambdaOnCover (x : Pair) : induce Z (quotient x) = quotient (lambda x) := by
  obtain ⟨t,rfl⟩ : ∃ t, pairXYZ t = x :=
    ⟨realXYZ x,(coordinatesHome _).symm.trans (coordinatesRight _)⟩
  have a : lambda (pairXYZ t) = pairXYZ ((R (Q Z))ᵀ *ᵥ t) := by
    apply Prod.ext <;> apply Complex.ext <;>
       simp [lambda,pairXYZ,Z,Matrix.mulVec,dotProduct,Fin.sum_univ_four,rentry,qentry,
          Complex.mul_re,Complex.mul_im] <;> ring
  rw [quotientReal,a,quotientReal,actualIsogeny.lift]

end
end KSSeed
