module

public import LogRank.HalveFlowPower

/-! Pay for a contraction in the original singular coordinates. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.HalveFlow

open Finset Matrix Real Angle Moment
open scoped Classical

open BinaryGrowth StatePick
variable {H L : Type} [Fintype H] [Fintype L] {A : Matrix H L ℝ}
  {K : ℕ}

theorem col_charge (W : View (Aᵀ * A)) (i : L) :
    test A (W.O.col i) = W.d i := by
  rw [test_cov, spectral_col W, dotProduct_smul, smul_eq_mul, spectral_unit, mul_one]

theorem trace_test_eq (W : View (Aᵀ * A)) (T : Matrix H H ℝ) (n : ℕ) :
    (((T * A)ᵀ * (T * A)) * (Aᵀ * A)^n).trace =
      ∑ i, W.d i ^ n * test T (A *ᵥ W.O.col i) := by
  rw [coord_power W, trace_build]
  refine sum_congr rfl fun i _ => ?_
  rw [← test_cov, test, ← mulVec_mulVec]
  rfl

theorem loss_left (hk : 0 < K) (W : View (Aᵀ * A)) {T J : Matrix H H ℝ}
    (ht : Cuts T J) :
    ∑ i, W.d i ^ (K-1) * test J (A *ᵥ W.O.col i) ≤
      2 * (pot K A - pot K (T * A)) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have h := rect_loss ht.1 A n
  rw [trace_mul_comm, trace_test_eq W T n] at h
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (sub_le_sub_left h (pot (n.succ) A)) (by norm_num : (0:ℝ) ≤ 2))
  rw [pot, trace_power W, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [Nat.succ_sub_one, pow_succ]
  have hq := ht.2 (A *ᵥ W.O.col i)
  change test J _ ≤ 2 * (test A (W.O.col i) - test T _) at hq
  rw [col_charge W] at hq
  linarith only [mul_le_mul_of_nonneg_left hq (pow_nonneg (W.nn i) n)]

theorem loss_right (hk : 0 < K) (W : View (Aᵀ * A)) {T J : Matrix L L ℝ}
    (ht : Cuts T J) :
    ∑ i, W.d i ^ K * test J (W.O.col i) ≤
      2 * (pot K A - pot K (A * Tᵀ)) := by
  have h : pot K (A * Tᵀ) ≤ ((Tᵀ * T) * (Aᵀ * A)^K).trace := by
    rw [← pot_swap _ hk, transpose_mul, transpose_transpose]
    have he := rect_loss_left ht.1 Aᵀ (K-1)
    rwa [transpose_transpose, Nat.sub_add_cancel hk] at he
  rw [coord_power W, trace_build] at h
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (sub_le_sub_left h (pot K A)) (by norm_num : (0:ℝ) ≤ 2))
  rw [pot, trace_power W, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← test_cov]
  have hq := ht.2 (W.O.col i)
  rw [spectral_unit] at hq
  linarith only [mul_le_mul_of_nonneg_left hq (pow_nonneg (W.nn i) K)]

end LogRank.HalveFlow
