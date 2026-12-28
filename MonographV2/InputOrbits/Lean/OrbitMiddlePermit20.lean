import OrbitMiddleModel20

namespace MF25.FullOrbit.Degree20
open Polynomial StructureCompetition.PrefixFamilies StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000
set_option linter.style.longLine false

theorem centerU : baseU (X:ℝ[X]) ∈ spaceA := by
  rw [memA]
  simp only [baseU]
  norm_num [OrbitZero.A,coeff_ofNat_mul,coeff_X_pow,coeff_X,coeff_one,coeff_neg]
  all_goals compute_degree!

theorem directionU (i : Fin 21) : armU (X:ℝ[X]) i ∈ spaceA := by
  rw [memA]
  unfold armU
  split_ifs <;> norm_num [OrbitZero.A,coeff_X_pow,coeff_X,coeff_one,coeff_ofNat_mul]
  all_goals compute_degree!

theorem centerV : baseV (X:ℝ[X]) ∈ spaceA := by
  rw [memA]
  simp only [baseV]
  norm_num [OrbitZero.A,coeff_ofNat_mul,coeff_X_pow,coeff_X,coeff_one,coeff_neg]
  all_goals compute_degree!

theorem directionV (i : Fin 21) : armV (X:ℝ[X]) i ∈ spaceA := by
  rw [memA]
  unfold armV
  split_ifs <;> norm_num [OrbitZero.A,coeff_X_pow,coeff_X,coeff_one,coeff_ofNat_mul]
  all_goals compute_degree!

theorem centerD : baseD (X:ℝ[X]) ∈ spaceA := by
  rw [memA]
  simp only [baseD]
  norm_num [OrbitZero.A,coeff_ofNat_mul,coeff_X_pow,coeff_X,coeff_one,coeff_neg]
  all_goals compute_degree!

theorem directionD (i : Fin 21) : armD (X:ℝ[X]) i ∈ spaceA := by
  rw [memA]
  unfold armD
  split_ifs <;> norm_num [OrbitZero.A,coeff_X_pow,coeff_X,coeff_one,coeff_ofNat_mul]
  all_goals compute_degree!

theorem inputs : (pack (X:ℝ[X])).Inputs spaceA :=
  ⟨⟨centerU,directionU⟩,⟨centerV,directionV⟩,⟨centerD,directionD⟩⟩

#print axioms inputs
end
end MF25.FullOrbit.Degree20
