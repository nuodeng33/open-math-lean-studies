import RailBound
import Mathlib.Data.Matrix.Mul

namespace QuiverTransport
open Module Finset
noncomputable section

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]
variable {J : Type*} [Fintype J]

def blend (P : Matrix J J K) (A : V →ₗ[K] W) : (J → V) →ₗ[K] (J → W) where
  toFun x i := ∑ j, P i j • A (x j)
  map_add' x y := by
    ext i
    simp [map_add,smul_add,sum_add_distrib]
  map_smul' c x := by
    ext i
    simp [Finset.smul_sum, smul_comm c]

theorem unmix [DecidableEq J] {P Q : Matrix J J K} (h : Q * P = 1)
    (A : V →ₗ[K] W) (x : J → V) (i : J) :
    (∑ j, Q i j • blend P A x j) = A (x i) := by
  change (∑ j, Q i j • (∑ k, P j k • A (x k))) = _
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, ← Matrix.mul_apply, h, Matrix.one_apply]
  simp [ite_smul]

theorem reflects_blend [DecidableEq J] {P Q : Matrix J J K} (h : Q * P = 1)
    (A : V →ₗ[K] W) : Reflects A (blend P A) := by
  intro Z
  ext x
  rw [Submodule.mem_comap,mem_copies,mem_copies]
  constructor
  · intro hx i
    rw [Submodule.mem_comap, ← unmix h A x i]
    exact Z.sum_mem fun j _ => Z.smul_mem _ (hx j)
  · intro hx i
    exact Z.sum_mem fun j _ => Z.smul_mem (P i j) (Submodule.mem_comap.mp (hx j))

end
end QuiverTransport
