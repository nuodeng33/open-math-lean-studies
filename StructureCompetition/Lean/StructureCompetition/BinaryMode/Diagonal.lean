module

public import StructureCompetition.BinaryMode.Entry

/-! Two diagonal entries of the binary cube and their disjoint Hamming stars. -/

@[expose] public section

namespace StructureCompetition.BinaryMode
open TensorProduct Filter Topology Set Module
open scoped RealInnerProductSpace TensorProduct
noncomputable section

def diagonal : Tensor 2 2 :=
  pure (standard 2 0) (standard 2 0) (standard 2 0) +
  pure (standard 2 1) (standard 2 1) (standard 2 1)

theorem standard_inner {n : ℕ} (i j : Fin n) :
    ⟪standard n i,standard n j⟫ = if i=j then 1 else 0 := by
  by_cases h : i=j
  · rw [h,ite_eq_left rfl,real_inner_self_eq_norm_sq,(standard n).orthonormal.1 j,one_pow]
  rw [ite_eq_right h]
  exact (standard n).orthonormal.2 h

theorem diagonal_value (x y : Vec 2) :
    diagonal (x ⊗ₜ[ℝ] y) = (x 0*y 0) • standard 2 0 + (x 1*y 1) • standard 2 1 := by
  change pure _ _ _ _ + pure _ _ _ _ = _
  rw [pure_apply,pure_apply,TensorProduct.inner_tmul,TensorProduct.inner_tmul]
  simp only [standard,EuclideanSpace.basisFun_inner]

theorem diagonal_entry (i j k : Fin 2) :
    entry diagonal i j k = if i=j ∧ j=k then 1 else 0 := by
  change ⟪standard 2 i,pure _ _ _ _ + pure _ _ _ _⟫=_
  rw [pure_apply,pure_apply,TensorProduct.inner_tmul,TensorProduct.inner_tmul,
    inner_add_right,real_inner_smul_right,real_inner_smul_right]
  simp only [standard_inner]
  have cases (e : Fin 2) : e=0 ∨ e=1 := by omega
  rcases cases i with rfl|rfl <;> rcases cases j with rfl|rfl <;>
    rcases cases k with rfl|rfl <;> norm_num

theorem diagonal_spectral : spectral diagonal = 1 := by
  apply le_antisymm
  · apply (spectral_le_iff (by decide) _ _).mpr
    intro x hx y hy
    apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
    have h : x 0 ^2+x 1 ^2=1 := by rw [←binary_sq,hx,one_pow]
    have h' : y 0 ^2+y 1 ^2=1 := by rw [←binary_sq,hy,one_pow]
    rw [diagonal_value,norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,
      standard_inner]
    simp only [norm_smul,Real.norm_eq_abs,mul_pow,OrthonormalBasis.norm_eq_one,
      one_pow,sq_abs,Fin.zero_ne_one,ite_false]
    have eq := congrArg₂ (·*·) h h'
    linarith only [eq,sq_nonneg (x 0*y 1),sq_nonneg (x 1*y 0)]
  have h := entry_bound diagonal 0 0 0
  simpa [diagonal_entry] using h

theorem diagonal_energy : energy diagonal = 2 := by
  rw [entry_energy]
  simp only [Fin.sum_univ_two]
  norm_num [diagonal_entry]

theorem diagonal_ne : diagonal≠0 :=
  (energy_zero_iff diagonal).not.mp (by rw [diagonal_energy];norm_num)

theorem diagonal_ratio : ratio diagonal ^ 2=1/2 := by
  rw [ratio_sq,diagonal_spectral,diagonal_energy,one_pow]

theorem diagonal_nonglobal : ¬GlobalMinimum diagonal := by
  rw [global_iff_ratio (by decide) le_rfl diagonal_ne,diagonal_ratio,capacity]
  norm_num [show ¬Odd 2 by decide]

def starEnergy (T : Tensor 2 2) (i j : Fin 2) : ℝ :=
  entry T i i i ^ 2 + (entry T j i i ^ 2 + entry T i j i ^ 2 + entry T i i j ^ 2)

theorem stars_partition (T : Tensor 2 2) :
    energy T = starEnergy T 0 1 + starEnergy T 1 0 := by
  simp only [entry_energy,Fin.sum_univ_two,starEnergy]
  ring

end
end StructureCompetition.BinaryMode
