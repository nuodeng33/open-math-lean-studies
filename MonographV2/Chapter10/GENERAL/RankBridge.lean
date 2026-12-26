import RealPolynomialDerivative
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
namespace MF01.General
open MvPolynomial
noncomputable section

def evalVec (p : Fin 3 → Q) (x:R3) : R3 := fun i => eval x (p i)

def realJac (p : Fin 3 → Q) (x:R3) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => eval x (pderiv j (p i))

theorem evalVec_contDiff (p : Fin 3→Q) : ContDiff ℝ 1 (evalVec p) :=
  contDiff_pi.mpr (fun i => eval_contDiff (p i))

theorem evalVec_fderiv (p : Fin 3→Q) (x:R3) :
    (fderiv ℝ (evalVec p) x).toLinearMap = (realJac p x).mulVecLin := by
  apply (Pi.basisFun ℝ (Fin 3)).ext
  intro j
  rw [Pi.basisFun_apply]
  funext i
  change (fderiv ℝ (evalVec p) x (e j)) i = _
  unfold evalVec
  rw [fderiv_pi (fun i => (eval_contDiff (p i)).differentiable one_ne_zero x)]
  rw [ContinuousLinearMap.pi_apply, pderiv_real]
  simp [realJac,Matrix.col_apply]

theorem jac_det_real (p : Fin 3→Q) (x:R3) :
    (realJac p x).det = eval x (Matrix.det (fun i j : Fin 3 => pderiv j (p i))) := by
  symm
  exact (eval x).map_det (fun i j : Fin 3 => pderiv j (p i))

set_option maxHeartbeats 1000000 in
theorem evalVec_invertible (p : Fin 3→Q) (x:R3)
    (h : (realJac p x).det ≠ 0) : (fderiv ℝ (evalVec p) x).IsInvertible := by
  let f := fderiv ℝ (evalVec p) x
  have hunit : IsUnit (realJac p x) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h)
  have hinj : Function.Injective f.toLinearMap := by
    change Function.Injective (↑((fderiv ℝ (evalVec p) x).toLinearMap) : R3 → R3)
    rw [evalVec_fderiv]
    change Function.Injective (realJac p x).mulVec
    exact Matrix.mulVec_injective_iff_isUnit.mpr hunit
  have hsurj : Function.Surjective f.toLinearMap := by
    change Function.Surjective (↑((fderiv ℝ (evalVec p) x).toLinearMap) : R3 → R3)
    rw [evalVec_fderiv]
    change Function.Surjective (realJac p x).mulVec
    exact Matrix.mulVec_surjective_iff_isUnit.mpr hunit
  let eq := (LinearEquiv.ofBijective f.toLinearMap ⟨hinj,hsurj⟩).toContinuousLinearEquiv
  exact ⟨eq, ContinuousLinearMap.ext fun _ => rfl⟩

theorem affine_regular (A B Cc:ℝ) (L : Matrix (Fin 3) (Fin 3) ℝ) (v x:R3)
    (h : eval x (affineJac A B Cc L v).det ≠ 0) :
    (fderiv ℝ (evalVec (affineQuadrics A B Cc L v)) x).IsInvertible := by
  apply evalVec_invertible
  rw [jac_det_real]
  exact h

#print axioms evalVec_fderiv
#print axioms affine_regular
end
end MF01.General
