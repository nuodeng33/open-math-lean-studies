module

public import StructureCompetition.PrefixFamilies.Correction
public import Mathlib.Tactic.LinearCombination

/-! PREFIX-CONTACT §3. The residual tests and the two linear equations recovering the remaining coefficients. -/
@[expose] public section
namespace StructureCompetition.PrefixFamilies
open Polynomial
open scoped Polynomial
noncomputable section

variable {Y W D M N n B : ℝ[X]} {a : ℝ}

/-- Here the published parameter t equals the inverse square of the sextic pivot a. -/
def comparison (a : ℝ) (Y W D : ℝ[X]) :=
  C (a^2)⁻¹ * (W^2-Y) + C 2 * W * D + C (a^2) * D^2

def discrepancy (a : ℝ) (Y W D n : ℝ[X]) := comparison a Y W D - n^2

theorem normalized_equation (ha : a ≠ 0) :
    discrepancy a Y W (scaledRoot M W a) (scaledArm N a) =
      C (a^2)⁻¹ * (M^2-N^2-Y) := by
  have cancel : C ((a^2)⁻¹) * C (a^2) = (1:ℝ[X]) := by
    rw [← map_mul,inv_mul_cancel₀ (pow_ne_zero 2 ha),map_one]
  rw [discrepancy,comparison,scaledRoot,scaledArm,mul_pow (C a⁻¹),←map_pow,inv_pow,map_ofNat]
  linear_combination (C ((a^2)⁻¹) * (M-W)^2) * cancel

theorem residual_equation (ha : a ≠ 0) (eq : Y = M^2-N^2+B) :
    discrepancy a Y W (scaledRoot M W a) (scaledArm N a) =
      -(C (a^2)⁻¹ * B) := by
  rw [normalized_equation ha,eq]
  ring

theorem reverse_equation (ha : a ≠ 0) :
    Y = (W + C (a^2)*D)^2 - (C a*n)^2 - C (a^2)*discrepancy a Y W D n := by
  have cancel : C (a^2) * C ((a^2)⁻¹) = (1:ℝ[X]) := by
    rw [← map_mul,mul_inv_cancel₀ (pow_ne_zero 2 ha),map_one]
  rw [discrepancy,comparison,mul_pow (C a),←map_pow,map_ofNat]
  linear_combination (W^2-Y) * cancel

theorem lower_square_rows (m : n.Monic) (d : n.natDegree = 6) :
    (n^2).coeff 8 = 2*n.coeff 2 + (n.coeff 4)^2 + 2*n.coeff 5*n.coeff 3 ∧
    (n^2).coeff 7 = 2*n.coeff 1 + 2*n.coeff 5*n.coeff 2 + 2*n.coeff 4*n.coeff 3 := by
  have head : n.coeff 6 = 1 := by rw [←d,m.coeff_natDegree]
  constructor <;> rw [pow_two,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] <;>
    simp (disch := decide) [Finset.sum_range_succ,head,beyond d.le]
  all_goals ring

theorem last_unknowns (m : n.Monic) (d : n.natDegree = 6)
    (low : (discrepancy a Y W D n).natDegree ≤ 6) :
    2*n.coeff 2 = (comparison a Y W D).coeff 8 - (n.coeff 4)^2 -
      2*n.coeff 5*n.coeff 3 ∧
    2*n.coeff 1 = (comparison a Y W D).coeff 7 - 2*n.coeff 5*n.coeff 2 -
      2*n.coeff 4*n.coeff 3 := by
  have b := beyond low (show 6 < 8 by decide)
  have c := beyond low (show 6 < 7 by decide)
  obtain ⟨r,s⟩ := lower_square_rows m d
  rw [discrepancy,coeff_sub,r] at b
  rw [discrepancy,coeff_sub,s] at c
  constructor
  · linarith only [b]
  · linarith only [c]

end
end StructureCompetition.PrefixFamilies
