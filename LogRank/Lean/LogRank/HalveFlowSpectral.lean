module

public import LogRank.HalveFlowBase
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.Convex.Mul

/-! Coordinates, trace and Jensen inequalities in a positive spectral basis. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.HalveFlow

open Finset Matrix Real Angle Moment
open scoped Classical

open BinaryGrowth StatePick
variable {H L : Type} [Fintype H] [Fintype L]
  {X : Matrix L L ℝ}

omit [Fintype L] in
theorem gram_psd (A : Matrix H L ℝ) : (Aᵀ * A).PosSemidef := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self A

theorem spectral_col (W : View X) (i : L) :
    X *ᵥ W.O.col i = W.d i • W.O.col i := by
  conv => lhs; arg 1; rw [W.eq, rebuild]
  rw [← mulVec_mulVec, show W.Oᵀ *ᵥ W.O.col i = Pi.single i 1 by
    rw [← mulVec_single_one W.O i, mulVec_mulVec, W.right, one_mulVec], mulVec_single_one]
  ext j
  rw [col_apply, mul_diagonal, Pi.smul_apply, smul_eq_mul, col_apply, mul_comm]

theorem spectral_dot (W : View X) (i j : L) :
    W.O.col i ⬝ᵥ W.O.col j = if i = j then 1 else 0 := by
  change (W.Oᵀ * W.O) i j = _
  rw [W.right, Matrix.one_apply]

theorem spectral_unit (W : View X) (i : L) :
    W.O.col i ⬝ᵥ W.O.col i = 1 := by simp [spectral_dot]

theorem coord_norm (W : View X) (v : L → ℝ) :
    ∑ i, ((W.Oᵀ *ᵥ v) i)^2 = v ⬝ᵥ v := by
  simp only [sq]
  change (W.Oᵀ *ᵥ v) ⬝ᵥ (W.Oᵀ *ᵥ v) = _
  rw [dotProduct_mulVec, ← mulVec_transpose, transpose_transpose, mulVec_mulVec,
    W.left, one_mulVec]

theorem coord_ray (O : Matrix L L ℝ) (a v : L → ℝ) :
    v ⬝ᵥ (rebuild O a) *ᵥ v = ∑ i, ((Oᵀ *ᵥ v) i)^2 * a i := by
  rw [rebuild, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
    ← mulVec_transpose]
  change (Oᵀ *ᵥ v) ⬝ᵥ diagonal a *ᵥ (Oᵀ *ᵥ v) = _
  rw [dotProduct]
  refine sum_congr rfl fun i _ => ?_
  rw [mulVec_diagonal]
  ring

theorem coord_power (W : View X) (n : ℕ) :
    X^n = rebuild W.O (fun i => W.d i ^ n) := by
  induction n with
  | zero => simp only [pow_zero, rebuild, diagonal_one, Matrix.mul_one, W.left]
  | succ n ih =>
    rw [pow_succ, ih]
    conv => lhs; arg 2; rw [W.eq]
    rw [build_prod W.right]
    simp only [pow_succ]

theorem trace_power (W : View X) (n : ℕ) :
    (X^n).trace = ∑ i, W.d i ^ n := by
  rw [coord_power W, rebuild, trace_mul_comm, ← Matrix.mul_assoc, W.right, Matrix.one_mul,
    trace_diagonal]

theorem ray_power (W : View X) (v : L → ℝ) (hv : v ⬝ᵥ v = 1) (n : ℕ) :
    (v ⬝ᵥ X *ᵥ v)^n ≤ v ⬝ᵥ (X^n) *ᵥ v := by
  have hj := (convexOn_pow (𝕜 := ℝ) n).map_sum_le
    (fun i _ => sq_nonneg ((W.Oᵀ *ᵥ v) i)) ((coord_norm W v).trans hv)
    (p := W.d) (fun i _ => W.nn i)
  conv => lhs; arg 1; arg 2; arg 1; rw [W.eq]
  rw [coord_ray, coord_power W, coord_ray]
  simpa only [smul_eq_mul] using hj

theorem trace_build (X O : Matrix L L ℝ) (a : L → ℝ) :
    (X * rebuild O a).trace = ∑ i, a i * (O.col i ⬝ᵥ X *ᵥ O.col i) := by
  rw [rebuild, ← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc]
  simp only [trace, diag_apply, mul_diagonal]
  apply sum_congr rfl
  intro i _
  rw [mul_comm, Matrix.mul_assoc]
  change a i * (O.col i ⬝ᵥ (X * O).col i) = _
  rw [← mulVec_single_one (X * O) i, ← mulVec_mulVec, mulVec_single_one]

end LogRank.HalveFlow
