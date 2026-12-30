module

public import LogRank.BrookFireWindowSize

/-! The reversed estimate in an intermediate window retains the actual gradient load. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook

open Finset Real
open scoped Classical
open Equiv Matrix Jet Compression
open scoped ComplexConjugate
namespace Fire

variable {I : Type} [Fintype I] {d h n : ℕ}

variable {k : ℕ} {A : BranchMap I h} {Y : FieldOf I} {H : I → FieldOf I}
    {τ a c : I → ℝ} {L S E : ℝ}

theorem window_term (hd : 0 < d) (hk : 0 < k) (hL : 0 < L) (hS : 1 ≤ S)
    (hA : Cost A (64^h)) (ha : ∀ i, |a i| ≤ 1)
    (hc : ∀ i, (c i)^2 ≤ 2) (hτ : ∀ i, (τ i)^2 ≤ rate d L)
    (ht : Cost (Exchange.turn (screened A a c)) (64^h*2*((k:ℝ)⁻¹)^2))
    {s : Finset I} (hs : ∀ i, i ∉ s → a i = 0)
    (hp : 1 ≤ h) (hh : h ≤ d) (hy : Within d Y) (hH : ∀ i, Within (d-1) (H i))
    (hm : 2 * (sqMean d Y + (k:ℝ)⁻¹ * ∑ i ∈ s, sqMean d (part i Y)) ≤ 4096*S^2*E) :
    |bracket d Y (contractWord (branch A τ a c) H)| ≤
      fee L S h * √E * √(vsq d H) := by
  have hr := rate_pos hd hL
  have hcst := branch_cost hA (by positivity) ha hc (by norm_num) hτ
  have hu := branch_turn ht (by positivity) hτ
  rw [mul_right_comm _ (((k:ℝ)⁻¹)^2)] at hu
  have hsupp := branch_support A τ a c hs
  refine contractWord_bound _ hd hy hH (fee_pos hL (by linarith only [hS]) h).le ?_
  refine (emitWord_support_le (by positivity) hcst hu (by positivity) hsupp hp hh hy).trans ?_
  have hw : 0 ≤ (k:ℝ)⁻¹ * ∑ i ∈ s, sqMean d (part i Y) :=
    mul_nonneg (by positivity) (sum_nonneg fun _ _ => sqMean_nn _)
  refine le_trans ?_ (budget h hd hL (by norm_num) le_rfl (by norm_num)
    (add_nonneg (sqMean_nn _) hw) hm)
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [mul_comm ((8:ℝ)^h) ((d:ℝ)^h),mul_assoc ((d:ℝ)^h) ((8:ℝ)^h)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [mul_add]
  exact add_le_add le_rfl (le_mul_of_one_le_left hw (one_le_pow₀ (by norm_num)))

end Fire
end LogRank.Square.Fast.Brook
