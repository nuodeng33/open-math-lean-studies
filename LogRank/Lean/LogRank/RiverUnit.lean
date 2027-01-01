module

public import LogRank.RiverTransfer

/-! Normalize two mean-square balanced lists and compute their common reference measurement. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.River

open Finset Real
open scoped Classical
open Matrix Moment Angle Compression Equinox
variable {X Y H J Z W : Type} [Fintype H] [Fintype J] [Fintype Z] [Fintype W]
  {f : X → Y → Bool} {U : Finset X} {T : Finset Y}
  {x : X → H → ℝ} {y : Y → H → ℝ} {L c a b ε η : ℝ}
  {m n k r : ℕ}


def half (x : X → H → ℝ) (i : X) := (√2)⁻¹ • x i

theorem half_norm {i : X} (hx : en (x i) ≤ 2) : en (half x i) ≤ 1 := by
  rw [half,Square.en_factor,inv_pow,sq_sqrt (by norm_num),inv_mul_le_iff₀ (by norm_num),mul_one]
  exact hx

theorem half_test (x : X → H → ℝ) (i j : X) :
    √(test (Grove.rowTest (half x i)) (x j)) = |x j ⬝ᵥ x i| / √2 := by
  rw [Grove.test_row,Real.sqrt_sq_eq_abs,half,dotProduct_smul,smul_eq_mul,
    abs_mul,abs_of_pos (by positivity : 0 < (√2)⁻¹),div_eq_inv_mul]

theorem half_mean (h : Aligned f U T x y) {i : X} (hi : i ∈ U) :
    √(Moment.avg U (fun j => test (Grove.rowTest (half x i)) (x j))) =
      (Equinox.norm f U T)⁻¹ / √2 := by
  have hv := norm_pos f h.row h.col
  simp only [Grove.test_row,half,dotProduct_smul,smul_eq_mul,mul_pow,avg_mul,h.purity i hi]
  rw [← mul_pow,Real.sqrt_sq_eq_abs,abs_of_pos (by positivity),div_eq_inv_mul]

theorem half_dot (x : X → H → ℝ) (i j : X) :
    |half x j ⬝ᵥ half x i| = |x j ⬝ᵥ x i|/2 := by
  rw [half,half,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,
    ← mul_assoc,← sq,inv_pow,sq_sqrt (by norm_num),abs_mul,abs_of_pos (by norm_num :
      (0:ℝ) < 2⁻¹),div_eq_inv_mul]

end LogRank.River
