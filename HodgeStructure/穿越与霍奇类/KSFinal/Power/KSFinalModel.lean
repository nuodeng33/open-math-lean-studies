import KSFinalSkew
import KSFinalIdentify
import Mathlib.LinearAlgebra.Matrix.BilinearForm

open CliffordAlgebra
namespace KSFinal
noncomputable section

variable {K M N : Type*} [Field K]
  [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  {Q : QuadraticForm K M} {Q' : QuadraticForm K N}

variable {n : ℕ} {J : Type*} [Fintype J] [DecidableEq J]
    (v : Module.Basis J K (even Q)) [Invertible (2:K)] [CharZero K]

namespace Frame
variable (B : Frame Q n)


def matrices (u : M) (hu : Q u ≠ 0) : Family K (Fin (n+1)) (Matrix J J K) where
  E i := LinearMap.toMatrixAlgEquiv v ((B.family u hu).E i)
  ν i := (B.family u hu).ν i
  nz i := (B.family u hu).nz i
  sq i := by rw [← map_mul, (B.family u hu).sq,map_smul,map_one]
  anti i j h := by rw [← map_mul, (B.family u hu).anti i j h,map_neg,map_mul]

omit [CharZero K] in
theorem vector_matrix (u : M) (hu : Q u ≠ 0) (i : Fin (n+1)) :
    (B.matrices v u hu).E i = LinearMap.toMatrix v v (act Q u (B.b i)) := rfl

include B in
theorem pairing_unit (h : even Q) (hu : IsUnit h.val)
    (hh : reverse h.val = -h.val) : IsUnit (LinearMap.BilinForm.toMatrix v (pairing h)) := by
  rw [Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero]
  exact (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero v).mp
    (pairing_nondegenerate B h hu hh)

omit [CharZero K] in
include B in
theorem pairing_transpose (h : even Q) (hh : reverse h.val = -h.val) :
    (LinearMap.BilinForm.toMatrix v (pairing h)).transpose =
      -(LinearMap.BilinForm.toMatrix v (pairing h)) := by
  ext i j
  rw [Matrix.transpose_apply,Matrix.neg_apply,LinearMap.BilinForm.toMatrix_apply,
    LinearMap.BilinForm.toMatrix_apply,pairing_skew B h hh]

omit [CharZero K] in
theorem matrix_selfadjoint (h : even Q) (u : M) (hu : Q u ≠ 0)
    (hc : h.val * ι Q u = ι Q u * h.val) (i : Fin (n+1)) :
    ((B.matrices v u hu).E i).transpose * (LinearMap.BilinForm.toMatrix v (pairing h)) =
    (LinearMap.BilinForm.toMatrix v (pairing h)) * (B.matrices v u hu).E i := by
  rw [B.vector_matrix, ← LinearMap.BilinForm.toMatrix_compLeft,
    ← LinearMap.BilinForm.toMatrix_compRight]
  apply congrArg (LinearMap.BilinForm.toMatrix v)
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  exact pairing_selfadjoint h u hc (B.b i) x y

end Frame
end
end KSFinal
