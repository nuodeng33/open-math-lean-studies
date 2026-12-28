import OrbitOpenModel34

namespace MF25.FullOrbit.Degree34
open Polynomial StructureCompetition.PrefixFamilies StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000
set_option linter.style.longLine false

theorem centerU : baseU (X:ℝ[X]) ∈ spaceB := by
  rw [memB]
  norm_num [baseU,OrbitZero.B,coeff_ofNat_mul,coeff_X_pow,coeff_X,coeff_one,coeff_neg]
  all_goals compute_degree!

theorem directionU (i : Fin 35) : armU (X:ℝ[X]) i ∈ spaceB := by
  rw [memB]
  unfold armU
  split_ifs <;> norm_num [OrbitZero.B,coeff_X_pow,coeff_X,coeff_one]
  all_goals compute_degree!

theorem limitU : Recipe.Limit 9 (baseU (X:ℝ[X])) (armU X) := by
  constructor
  · unfold baseU
    compute_degree!
  · intro i
    unfold armU
    split_ifs <;> compute_degree!

theorem centerV : baseV (X:ℝ[X]) ∈ spaceB := by
  rw [memB]
  norm_num [baseV,OrbitZero.B,coeff_ofNat_mul,coeff_X_pow,coeff_X,coeff_one,coeff_neg]
  all_goals compute_degree!

theorem directionV (i : Fin 35) : armV (X:ℝ[X]) i ∈ spaceB := by
  rw [memB]
  unfold armV
  split_ifs <;> norm_num [OrbitZero.B,coeff_X_pow,coeff_X,coeff_one]
  all_goals compute_degree!

theorem limitV : Recipe.Limit 8 (baseV (X:ℝ[X])) (armV X) := by
  constructor
  · unfold baseV
    compute_degree!
  · intro i
    unfold armV
    split_ifs <;> compute_degree!

theorem centerD : baseD (X:ℝ[X]) ∈ spaceB := by
  rw [memB]
  norm_num [baseD,OrbitZero.B,coeff_ofNat_mul,coeff_X_pow,coeff_X,coeff_one,coeff_neg]
  all_goals compute_degree!

theorem directionD (i : Fin 35) : armD (X:ℝ[X]) i ∈ spaceB := by
  rw [memB]
  unfold armD
  split_ifs <;> norm_num [OrbitZero.B,coeff_X_pow,coeff_X,coeff_one]
  all_goals compute_degree!

theorem centerE : baseE (X:ℝ[X]) ∈ spaceB := by
  rw [memB]
  norm_num [baseE,OrbitZero.B,coeff_ofNat_mul,coeff_X_pow,coeff_X,coeff_one,coeff_neg]
  all_goals compute_degree!

theorem directionE (i : Fin 35) : armE (X:ℝ[X]) i ∈ spaceB := by
  rw [memB]
  unfold armE
  split_ifs <;> norm_num [OrbitZero.B,coeff_X_pow,coeff_X,coeff_one]
  all_goals compute_degree!

theorem centerW : baseW (X:ℝ[X]) ∈ spaceB := by
  rw [memB]
  norm_num [baseW,OrbitZero.B,coeff_ofNat_mul,coeff_X_pow,coeff_X,coeff_one,coeff_neg]
  all_goals compute_degree!

theorem directionW (i : Fin 35) : armW (X:ℝ[X]) i ∈ spaceB := by
  rw [memB]
  unfold armW
  split_ifs <;> norm_num [OrbitZero.B,coeff_X_pow,coeff_X,coeff_one]
  all_goals compute_degree!

theorem permitted : (pack (X:ℝ[X])).Allowed spaceB 9 8 :=
  ⟨⟨centerU,directionU⟩,⟨centerV,directionV⟩,⟨centerD,directionD⟩,
    ⟨centerE,directionE⟩,⟨centerW,directionW⟩,limitU,limitV,
    fun p h => (boundB p h).trans (by decide)⟩

#print axioms permitted
end
end MF25.FullOrbit.Degree34
