module

public import LogRank.BrookNorm

/-! Young estimates with a freely chosen scale for moving one creation at a time. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook

open Finset Real
open scoped Classical
open Equiv Matrix Jet Compression
open scoped ComplexConjugate
variable {I J V : Type} [Fintype I] [Fintype J] [Fintype V] {d k n m : ℕ}
    {T : Matrix I (V × J) ℝ} {δ : ℝ}

theorem bracket_bias (d : ℕ) (F G : FieldOf I) (a : ℝ) :
    2*a*bracket d F G ≤ a^2*sqMean d F + sqMean d G := by
  have h := sqMean_nn (N := d) ((a:ℂ) • F - G)
  rw [← bracket_self,bracket_sub_left,bracket_sub_right,bracket_sub_right,
    bracket_smul_left,bracket_smul_left,bracket_smul_right,bracket_smul_right,
    bracket_self,bracket_self,bracket_symm d G F] at h
  linarith only [h]

theorem sqMean_add_twice (d : ℕ) (F G : FieldOf I) :
    sqMean d (F+G) ≤ 2*(sqMean d F + sqMean d G) := by
  rw [← bracket_self,bracket_add_left,bracket_add_right,bracket_add_right,
    bracket_self,bracket_self,bracket_symm d G F]
  linarith only [bracket_bias d F G 1]

theorem sum_bias (d : ℕ) (X Y : J → FieldOf I) (a : ℝ) :
    2*a*(∑ j, bracket d (X j) (Y j)) ≤ a^2*vsq d X + vsq d Y := by
  rw [Finset.mul_sum,vsq,vsq,Finset.mul_sum,← sum_add_distrib]
  exact sum_le_sum fun j _ => bracket_bias d _ _ _

end LogRank.Square.Fast.Brook
