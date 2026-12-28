import OrbitMiddleModel32

namespace MF25.FullOrbit.Degree32
open Polynomial StructureCompetition.PrefixFamilies StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000
set_option linter.style.longLine false

theorem centerU : baseU (X:ℝ[X]) ∈ spaceS := by
  rw [memS]
  simp only [baseU]
  norm_num [OrbitZero.S,coeff_ofNat_mul,coeff_X_pow,coeff_X,coeff_one,coeff_neg]
  all_goals compute_degree!

theorem directionU (i : Fin 33) : armU (X:ℝ[X]) i ∈ spaceS := by
  rw [memS]
  unfold armU
  split_ifs <;> norm_num [OrbitZero.S,coeff_X_pow,coeff_X,coeff_one,coeff_ofNat_mul]
  all_goals compute_degree!

theorem centerV : baseV (X:ℝ[X]) ∈ spaceS := by
  rw [memS]
  simp only [baseV]
  norm_num [OrbitZero.S,coeff_ofNat_mul,coeff_X_pow,coeff_X,coeff_one,coeff_neg]
  all_goals compute_degree!

theorem directionV (i : Fin 33) : armV (X:ℝ[X]) i ∈ spaceS := by
  rw [memS]
  unfold armV
  split_ifs <;> norm_num [OrbitZero.S,coeff_X_pow,coeff_X,coeff_one,coeff_ofNat_mul]
  all_goals compute_degree!

theorem centerD : baseD (X:ℝ[X]) ∈ spaceS := by
  rw [memS]
  simp only [baseD]
  norm_num [OrbitZero.S,coeff_ofNat_mul,coeff_X_pow,coeff_X,coeff_one,coeff_neg]
  all_goals compute_degree!

theorem directionD (i : Fin 33) : armD (X:ℝ[X]) i ∈ spaceS := by
  rw [memS]
  unfold armD
  split_ifs <;> norm_num [OrbitZero.S,coeff_X_pow,coeff_X,coeff_one,coeff_ofNat_mul]
  all_goals compute_degree!

theorem inputs : (pack (X:ℝ[X])).Inputs spaceS :=
  ⟨⟨centerU,directionU⟩,⟨centerV,directionV⟩,⟨centerD,directionD⟩⟩

#print axioms inputs
end
end MF25.FullOrbit.Degree32
