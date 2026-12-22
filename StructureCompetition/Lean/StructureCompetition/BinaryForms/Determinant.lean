module

public import StructureCompetition.BinaryForms.ProductGap

/-! The two strict Bombieri comparisons for arbitrary independent real linear factors. No integral formula is needed. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

variable {d e : ℕ} {P Q : ℝ[X]}

theorem expand_quadratic (a b c e : ℝ) (P : ℝ[X]) :
    lin a b * lin c e * P =
      (a*c) • P + (a*e+b*c) • (X*P) + (b*e) • (X^2*P) := by
  simp only [lin,smul_eq_C_mul,map_add,map_mul]
  ring

theorem determinant_identity (d : ℕ) (P : ℝ[X]) (a b c e : ℝ) :
    energy d (lin a b * lin c e * P) - pair d (lin a b ^ 2 * P) (lin c e ^ 2 * P) =
      (a*e-b*c)^2 * (energy d (X*P) - pair d P (X^2*P)) := by
  rw [sq (lin a b),sq (lin c e),expand_quadratic,expand_quadratic,expand_quadratic]
  simp only [energy,pair_add,pair_add_right,pair_scale,pair_scale_right,
    pair_comm d (X*P) P,pair_comm d (X^2*P) P,pair_comm d (X^2*P) (X*P)]
  ring

theorem independent_gap (hd : P.natDegree+2≤d) (hn : P≠0)
    {a b c e : ℝ} (he : a*e-b*c≠0) :
    pair d (lin a b ^ 2 * P) (lin c e ^ 2 * P) < energy d (lin a b * lin c e * P) := by
  apply sub_pos.mp
  rw [determinant_identity]
  exact mul_pos (sq_pos_of_ne_zero he) (sub_pos.mpr (product_gap hd hn))

theorem nonreal_gap (hd : P.natDegree+2≤d) (hn : P≠0)
    {a b c e : ℝ} (he : a*e-b*c≠0) :
    energy d ((lin a b ^ 2 + lin c e ^ 2) * P) <
      energy d ((lin a b ^ 2 - lin c e ^ 2) * P) +
      energy d ((2:ℝ) • (lin a b * lin c e * P)) := by
  have h := independent_gap hd hn he
  rw [add_mul,sub_mul,energy_scale,energy_difference]
  have e' := energy_step d (lin a b^2*P) (lin c e^2*P) 1
  rw [one_smul] at e'
  linarith only [h,e']

end
end StructureCompetition.BinaryForms
