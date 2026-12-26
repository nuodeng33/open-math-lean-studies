import FourBoundaryScaled
open Polynomial Filter
open scoped Topology
namespace MF01.FourBoundary
noncomputable def trialH (j : Fin 7 → ℝ) (b a : ℝ) : ℝ[X] :=
  leadingH a + C (8*a/b) * ∑ n : Fin 7, C (j n) * (X + C (-a))^n.val
noncomputable def trialK (k : Fin 6 → ℝ) (a : ℝ) : ℝ[X] :=
  ∑ n : Fin 6, C (k n) * (X + C (-a))^n.val

theorem trialH_normalized (j : Fin 7 → ℝ) (b a : ℝ) (ha : a ≠ 0) :
    (trialH j b a).coeff 6 = a^2 * normalizedH j b a⁻¹ 6 ∧
    (trialH j b a).coeff 5 = a^3 * normalizedH j b a⁻¹ 5 ∧
    (trialH j b a).coeff 3 = a^5 * normalizedH j b a⁻¹ 3 := by
  constructor
  · simp only [trialH, coeff_add, coeff_C_mul, (leadingH_coefficients a).1]
    simp only [Fin.sum_univ_succ, coeff_add, coeff_C_mul, coeff_X_add_C_pow]
    norm_num [normalizedH, Fin.sum_univ_succ, coeff_add, coeff_C_mul,
      coeff_X_add_C_pow, Nat.choose]
    field_simp
  constructor
  · simp only [trialH, coeff_add, coeff_C_mul, (leadingH_coefficients a).2.1]
    simp only [Fin.sum_univ_succ, coeff_add, coeff_C_mul, coeff_X_add_C_pow]
    norm_num [normalizedH, Fin.sum_univ_succ, coeff_add, coeff_C_mul,
      coeff_X_add_C_pow, Nat.choose]
    field_simp
  · simp only [trialH, coeff_add, coeff_C_mul, (leadingH_coefficients a).2.2]
    simp only [Fin.sum_univ_succ, coeff_add, coeff_C_mul, coeff_X_add_C_pow]
    norm_num [normalizedH, Fin.sum_univ_succ, coeff_add, coeff_C_mul,
      coeff_X_add_C_pow, Nat.choose]
    field_simp

theorem trialK_normalized (k : Fin 6 → ℝ) (a : ℝ) (ha : a ≠ 0) :
    (trialK k a).coeff 3 = a^2 * normalizedR k a⁻¹ 3 ∧
    (trialK k a).coeff 5 = normalizedR k a⁻¹ 5 := by
  constructor
  · simp only [trialK, Fin.sum_univ_succ, coeff_add, coeff_C_mul, coeff_X_add_C_pow]
    norm_num [trialK, normalizedR, Fin.sum_univ_succ, coeff_add, coeff_C_mul,
      coeff_X_add_C_pow, Nat.choose]
    field_simp
  · simp only [trialK, Fin.sum_univ_succ, coeff_add, coeff_C_mul, coeff_X_add_C_pow]
    norm_num [trialK, normalizedR, Fin.sum_univ_succ, coeff_add, coeff_C_mul,
      coeff_X_add_C_pow, Nat.choose]

#print axioms trialH_normalized
#print axioms trialK_normalized
end MF01.FourBoundary
