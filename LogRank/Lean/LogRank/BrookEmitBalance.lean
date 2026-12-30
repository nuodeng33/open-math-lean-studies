module

public import LogRank.BrookEmitScalar

/-! Balance two different word lengths without changing the quadrature order. -/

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

theorem balance_pair {X Y : J → FieldOf I} {u v A C R : ℝ}
    (ha : 0 < A) (hc : 0 < C) (hx : vsq d X ≤ C*u) (hy : vsq d Y ≤ A*R*v) :
    2*(∑ j, bracket d (X j) (Y j)) ≤ A*u + C*R*v := by
  have he := (sum_bias d X Y (A/C)).trans
    (add_le_add (mul_le_mul_of_nonneg_left hx (sq_nonneg _)) hy)
  apply le_of_mul_le_mul_left _ (div_pos ha hc)
  rw [← mul_assoc,mul_comm (A/C) 2]
  refine he.trans_eq ?_
  field_simp

theorem balance_letter {X Y : J → FieldOf I} {u v : ℝ}
    (hd : 0 < d) (hx : vsq d X ≤ (d:ℝ)^n*u)
    (hy : vsq d Y ≤ (4:ℝ)^m*(d:ℝ)^m*v) :
    2*(∑ j, bracket d (X j) (Y j)) ≤
      2^m*(d:ℝ)^m*u + 2^m*(d:ℝ)^n*v := by
  rw [mul_comm ((2:ℝ)^m) ((d:ℝ)^n)]
  refine balance_pair (by positivity) (by positivity) hx ?_
  have he : (2:ℝ)^m*(d:ℝ)^m*2^m = (4:ℝ)^m*(d:ℝ)^m := by
    rw [mul_right_comm,← mul_pow]
    norm_num
  rw [he]
  exact hy

end LogRank.Square.Fast.Brook
