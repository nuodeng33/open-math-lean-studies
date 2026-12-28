import OrbitOpenModel56

namespace MF25.FullOrbit.Degree56
open Polynomial StructureCompetition.PrefixFamilies StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000
set_option linter.style.longLine false

theorem centerU : baseU (X:ℝ[X]) ∈ spaceS := by
  rw [memS]
  norm_num [baseU,OrbitZero.S,coeff_ofNat_mul,coeff_X_pow,coeff_X,coeff_one,coeff_neg]
  all_goals compute_degree!

theorem directionU (i : Fin 57) : armU (X:ℝ[X]) i ∈ spaceS := by
  rw [memS]
  unfold armU
  split_ifs <;> norm_num [OrbitZero.S,coeff_X_pow,coeff_X,coeff_one]
  all_goals compute_degree!

theorem limitU : Recipe.Limit 14 (baseU (X:ℝ[X])) (armU X) := by
  constructor
  · unfold baseU
    compute_degree!
  · intro i
    unfold armU
    split_ifs <;> compute_degree!

theorem centerV : baseV (X:ℝ[X]) ∈ spaceS := by
  rw [memS]
  norm_num [baseV,OrbitZero.S,coeff_ofNat_mul,coeff_X_pow,coeff_X,coeff_one,coeff_neg]
  all_goals compute_degree!

theorem directionV (i : Fin 57) : armV (X:ℝ[X]) i ∈ spaceS := by
  rw [memS]
  unfold armV
  split_ifs <;> norm_num [OrbitZero.S,coeff_X_pow,coeff_X,coeff_one]
  all_goals compute_degree!

theorem limitV : Recipe.Limit 14 (baseV (X:ℝ[X])) (armV X) := by
  constructor
  · unfold baseV
    compute_degree!
  · intro i
    unfold armV
    split_ifs <;> compute_degree!

theorem centerD : baseD (X:ℝ[X]) ∈ spaceS := by
  rw [memS]
  norm_num [baseD,OrbitZero.S,coeff_ofNat_mul,coeff_X_pow,coeff_X,coeff_one,coeff_neg]
  all_goals compute_degree!

theorem directionD (i : Fin 57) : armD (X:ℝ[X]) i ∈ spaceS := by
  rw [memS]
  unfold armD
  split_ifs <;> norm_num [OrbitZero.S,coeff_X_pow,coeff_X,coeff_one]
  all_goals compute_degree!

theorem centerE : baseE (X:ℝ[X]) ∈ spaceS := by
  rw [memS]
  norm_num [baseE,OrbitZero.S,coeff_ofNat_mul,coeff_X_pow,coeff_X,coeff_one,coeff_neg]
  all_goals compute_degree!

theorem directionE (i : Fin 57) : armE (X:ℝ[X]) i ∈ spaceS := by
  rw [memS]
  unfold armE
  split_ifs <;> norm_num [OrbitZero.S,coeff_X_pow,coeff_X,coeff_one]
  all_goals compute_degree!

theorem centerW : baseW (X:ℝ[X]) ∈ spaceS := by
  rw [memS]
  norm_num [baseW,OrbitZero.S,coeff_ofNat_mul,coeff_X_pow,coeff_X,coeff_one,coeff_neg]
  all_goals compute_degree!

theorem directionW (i : Fin 57) : armW (X:ℝ[X]) i ∈ spaceS := by
  rw [memS]
  unfold armW
  split_ifs <;> norm_num [OrbitZero.S,coeff_X_pow,coeff_X,coeff_one]
  all_goals compute_degree!

theorem permitted : (pack (X:ℝ[X])).Allowed spaceS 14 14 :=
  ⟨⟨centerU,directionU⟩,⟨centerV,directionV⟩,⟨centerD,directionD⟩,
    ⟨centerE,directionE⟩,⟨centerW,directionW⟩,limitU,limitV,
    fun p h => (boundS p h).trans (by decide)⟩

#print axioms permitted
end
end MF25.FullOrbit.Degree56
