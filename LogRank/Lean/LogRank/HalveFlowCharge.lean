module

public import LogRank.HalveFlowFrame

/-! Charge each selected column to the drop in the trace potential. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.HalveFlow

open Finset Matrix Real Angle Moment
open scoped Classical

variable {H L : Type} [Fintype H] [Fintype L] {A : Matrix H L ℝ} {K m : ℕ}

namespace Pick
variable (S : Pick K A m)

theorem left_price (hk : 0 < K) (i : Fin m) :
    pot K A * S.leftFactor i ^ 2 ≤ (K:ℝ) * S.val i ^ (K-1) := by
  rw [S.left_sq, ← div_eq_mul_inv, div_le_iff₀ (mul_pos S.mp (S.vpos i))]
  refine (S.heavy i).trans_eq ?_
  change (K:ℝ)*m*S.val i^K = _
  rw [show S.val i^K = S.val i^(K-1) * S.val i by rw [← pow_succ,Nat.sub_add_cancel hk]]
  ring

theorem right_price (i : Fin m) :
    pot K A * S.rightFactor i ^ 2 ≤ 4 * (K:ℝ) * S.val i ^ K := by
  refine (mul_le_mul (S.heavy i) (S.right_cap i) (sq_nonneg _)
      (mul_nonneg (mul_nonneg (by positivity) S.mp.le)
        (pow_nonneg (S.vpos i).le _))).trans_eq ?_
  change (K:ℝ) * m * S.val i ^ K * (4 / (m:ℝ)) = _
  have := S.mp
  field_simp

theorem left (hk : 0 < K) (T J : Matrix H H ℝ) (ht : Cuts T J) :
    pot K A * mass (J * S.U) ≤ 2 * (K:ℝ) * (pot K A - pot K (T * A)) := by
  let f := fun j => S.W.d j ^ (K-1) * test J (A *ᵥ S.W.O.col j)
  have hn (j : L) : 0 ≤ f j :=
    mul_nonneg (pow_nonneg (S.W.nn j) _) (test_nonneg _ _)
  calc
    _ ≤ (K:ℝ) * ∑ i, f (S.e i) := by
      rw [test_mass, Finset.mul_sum, Finset.mul_sum]
      apply sum_le_sum
      intro i _
      rw [U_col,test_mul,← mul_assoc]
      exact (mul_le_mul_of_nonneg_right (S.left_price hk i)
        (test_nonneg _ _)).trans_eq (mul_assoc _ _ _)
    _ ≤ (K:ℝ) * (2 * (pot K A - pot K (T * A))) :=
      mul_le_mul_of_nonneg_left ((subset_sum S.e f hn).trans (loss_left hk S.W ht))
        (by positivity)
    _ = _ := by ring

theorem right (hk : 0 < K) (T J : Matrix L L ℝ) (ht : Cuts T J) :
    pot K A * mass (J * S.V) ≤ 8 * (K:ℝ) * (pot K A - pot K (A * Tᵀ)) := by
  let f := fun j => S.W.d j ^ K * test J (S.W.O.col j)
  have hn (j : L) : 0 ≤ f j :=
    mul_nonneg (pow_nonneg (S.W.nn j) _) (test_nonneg _ _)
  calc
    _ ≤ 4 * (K:ℝ) * ∑ i, f (S.e i) := by
      rw [test_mass, Finset.mul_sum, Finset.mul_sum]
      apply sum_le_sum
      intro i _
      rw [V_col,test_mul,← mul_assoc]
      exact (mul_le_mul_of_nonneg_right (S.right_price i)
        (test_nonneg _ _)).trans_eq (mul_assoc _ _ _)
    _ ≤ 4 * (K:ℝ) * (2 * (pot K A - pot K (A * Tᵀ))) :=
      mul_le_mul_of_nonneg_left ((subset_sum S.e f hn).trans (loss_right hk S.W ht))
        (by positivity)
    _ = _ := by ring

end Pick

end LogRank.HalveFlow
