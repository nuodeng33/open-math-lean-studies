import KSFullThetaGaussian

namespace KSSeed
open Complex
open scoped Matrix Manifold ContDiff
noncomputable section

def scaling : Pair ≃L[ℂ] Pair :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun p := (2:ℂ) • p
    invFun p := (1/2:ℂ) • p
    map_add' := smul_add _
    map_smul' := fun _ _ => smul_comm _ _ _
    left_inv := by intro x; simp only [smul_smul]; norm_num
    right_inv := by intro x; simp only [smul_smul]; norm_num }

def doubled (L : LatticeMap) : LatticeMap where
  matrix := L.matrix.trans scaling
  indices := L.indices + L.indices
  preserves := by
    intro a
    change (2:ℂ) • L.matrix (displacement a) = displacement (L.indices a + L.indices a)
    rw [L.preserves,displace,two_smul]
  cofinite := by
    obtain ⟨n,p,k⟩ := L.cofinite
    refine ⟨2*n,by omega,fun a => ?_⟩
    obtain ⟨b,h⟩ := k a
    exact ⟨b,by rw [AddMonoidHom.add_apply,h,mul_smul,two_smul]⟩

theorem twiceMatrix (L : LatticeMap) (x : Pair) :
    (doubled L).matrix x = (2:ℂ) • L.matrix x := rfl

theorem phaseDouble (n : ℤ) (z : ℂ) :
    phase (n+n) ((2:ℂ)*z) = (phase n z)^4 := by
  rw [phase,phase,←Complex.exp_natCast_mul]
  congr 1
  push_cast
  ring

theorem determinantLine (L : LatticeMap) (a : Period) (x : Pair) :
    (doubled L).factor a x = (L.factor a x)^4 := by
  rw [LatticeMap.factor,twiceMatrix]
  change phase ((L.indices a).2.2+(L.indices a).2.2) (2*(L.matrix x).2) /
      phase ((L.indices a).1.2+(L.indices a).1.2) (2*(L.matrix x).1) =
      (phase _ _ / phase _ _)^4
  rw [phaseDouble,phaseDouble,div_pow]

def lambda (x : Pair) : Pair := ((2+2*I)*x.1,2*x.2)

theorem acts (j : Bool) (x : Pair) :
    (doubled (mid j)).matrix x = (before j).matrix (lambda x) := by
  rw [twiceMatrix]
  change (2:ℂ) • (toC (middle j)*x.1,toC (middle j)*x.1+x.2) =
    (toC (initial j)*((2+2*I)*x.1),toC (initial j)*((2+2*I)*x.1)+2*x.2)
  cases j <;> apply Prod.ext <;> apply Complex.ext <;>
    simp [initial,middle,toC,Complex.mul_re,Complex.mul_im] <;> ring

theorem ratio (j : Bool) (x : Pair) :
    ((before j).matrix x).2 * star (((before j).matrix x).2) -
    ((before j).matrix x).1 * star (((before j).matrix x).1) =
       star x.1 * signB j * x.2 + star x.2 * star (signB j) * x.1 + x.2 * star x.2 := by
  change (toC (initial j)*x.1+x.2) * star (toC (initial j)*x.1+x.2) -
    (toC (initial j)*x.1) * star (toC (initial j)*x.1) = _
  cases j <;> apply Complex.ext <;>
    simp [initial,signB,toC,Complex.mul_re,Complex.mul_im] <;> ring

end
end KSSeed
