module

public import StructureCompetition.BinaryForms.CubicEstimate

/-! Unrestricted real perturbations of the canonical diagonal cubic, tested only on diagonal vectors. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d : ℕ} {P : ℝ[X]} {δ : ℝ}

theorem hom_spectral_sq (d : ℕ) (P : ℝ[X]) {x y : ℝ} (hu : 0<x^2+y^2) :
    hom d P x y ^ 2≤spectral d P^2*(x^2+y^2)^d := by
  let r := Real.sqrt (x^2+y^2)
  have hr : 0<r := Real.sqrt_pos.mpr hu
  have he : r^2=x^2+y^2 := Real.sq_sqrt hu.le
  have h₁ : (x/r)^2+(y/r)^2=1 := by
    rw [div_pow,div_pow,←add_div,he,div_self hu.ne']
  have hv := pow_le_pow_left₀ (abs_nonneg _) (hom_le d P h₁) 2
  rw [sq_abs] at hv
  have hm := hom_scale d P r (x/r) (y/r)
  rw [mul_div_cancel₀ _ hr.ne',mul_div_cancel₀ _ hr.ne'] at hm
  rw [hm,mul_pow,←he,←pow_mul,mul_comm d,←pow_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right hv (by positivity)

theorem cubic_coeff_energy (P : ℝ[X]) : energy 3 P=
    P.coeff 0^2+3*(P.coeff 1/3)^2+3*(P.coeff 2/3)^2+P.coeff 3^2 := by
  norm_num [energy_eq,Finset.sum_range_succ,Nat.choose]
  ring

theorem cubic_near (hd : 0≤δ) (h : bombieri 3 (P-diagonalCubic)≤δ) :
    |P.coeff 0-1|≤δ ∧ |P.coeff 1/3|≤δ ∧ |P.coeff 2/3|≤δ ∧ |P.coeff 3-1|≤δ := by
  have he := pow_le_pow_left₀ (bombieri_nonneg _ _) h 2
  rw [bombieri_sq,cubic_coeff_energy] at he
  simp only [coeff_sub,diagonalCubic,coeff_add,coeff_X_pow,coeff_one] at he
  norm_num at he
  refine ⟨abs_le_of_sq_le_sq ?_ hd,abs_le_of_sq_le_sq ?_ hd,abs_le_of_sq_le_sq ?_ hd,
    abs_le_of_sq_le_sq ?_ hd⟩ <;>
    linarith only [he,sq_nonneg (P.coeff 0-1),sq_nonneg (P.coeff 3-1),
      sq_nonneg (P.coeff 1),sq_nonneg (P.coeff 2)]

theorem cubic_first_test (P : ℝ[X]) (v : ℝ) :
    (P.coeff 0+3*(P.coeff 1/3)*v+3*(P.coeff 2/3)*v^2+P.coeff 3*v^3)^2≤
      spectral 3 P^2*(1+v^2)^3 := by
  have he := hom_spectral_sq 3 P (x := 1) (y := v) (by positivity)
  norm_num [hom,Finset.sum_range_succ] at he
  convert he using 2
  ring

theorem cubic_second_test (P : ℝ[X]) (v : ℝ) :
    (P.coeff 3+3*(P.coeff 2/3)*v+3*(P.coeff 1/3)*v^2+P.coeff 0*v^3)^2≤
      spectral 3 P^2*(1+v^2)^3 := by
  have he := hom_spectral_sq 3 P (x := v) (y := 1) (by positivity)
  norm_num [hom,Finset.sum_range_succ] at he
  rw [add_comm 1]
  convert he using 2
  ring

end
end StructureCompetition.BinaryForms
