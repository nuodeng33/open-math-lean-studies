module

public import LogRank.BrookFireRewards
public import LogRank.BrookFireCost

/-! Uniform estimates for a direct block and for the block requiring reversal. -/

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

variable {A : BranchMap I h} {Y : FieldOf I} {H : I → FieldOf I}
    {τ a c : I → ℝ} {L s B E : ℝ}

theorem direct_term (hd : 0 < d) (hL : 0 < L) (hs : 1 ≤ s)
    (hA : Cost A (64^h)) (ha : ∀ i, |a i| ≤ 1)
    (hc : ∀ i, (c i)^2 ≤ B) (hb : 0 ≤ B) (hτ : ∀ i, (τ i)^2 ≤ rate d L)
    {S : Finset I} (hS : ∀ i, i ∉ S → a i = 0) (hh : h ≤ d)
    (hy : Within d Y) (hH : ∀ i, Within (d-1) (H i))
    (hm : B*(∑ i ∈ S, sqMean d (part i Y)) ≤ 4096*s^2 * E) :
    |bracket d Y (contractWord (branch A τ a c) H)| ≤
      fee L s h * √E * √(vsq d H) := by
  have hp := rate_pos hd hL
  have hcst := branch_cost hA (by positivity) ha hc hb hτ
  have hsupp := branch_support A τ a c hS
  refine contractWord_bound _ hd hy hH (fee_pos hL (by linarith only [hs]) h).le ?_
  refine (emitWord_direct_le (by positivity) hcst hsupp hh hy).trans ?_
  exact budget h hd hL (by norm_num) (by norm_num) hb
    (sum_nonneg fun _ _ => sqMean_nn _) hm

theorem reversed_term (hd : 0 < d) (hL : 0 < L) (hs : 1 ≤ s)
    (hA : Cost A (64^h)) (ha : ∀ i, |a i| ≤ 1)
    (hc : ∀ i, (c i)^2 ≤ 2) (hτ : ∀ i, (τ i)^2 ≤ rate d L)
    (ht : Cost (Exchange.turn (screened A a c)) (64^h*2*((d:ℝ)⁻¹)^2))
    (hp : 1 ≤ h) (hh : h ≤ d) (hy : Within d Y) (hH : ∀ i, Within (d-1) (H i))
    (hm : 2*sqMean d Y ≤ 4096*s^2 * E) :
    |bracket d Y (contractWord (branch A τ a c) H)| ≤
      fee L s h * √E * √(vsq d H) := by
  have hr := rate_pos hd hL
  have hcst := branch_cost hA (by positivity) ha hc (by norm_num) hτ
  have hu := branch_turn ht (by positivity) hτ
  rw [mul_right_comm _ (((d:ℝ)⁻¹)^2)] at hu
  have hδ : (d:ℝ)⁻¹*d ≤ 1 := (inv_mul_cancel₀ (by positivity : (d:ℝ) ≠ 0)).le
  refine contractWord_bound _ hd hy hH (fee_pos hL (by linarith only [hs]) h).le ?_
  refine (emitWord_scaled (by positivity) hcst hu (by positivity) hδ hp hh hy).trans ?_
  exact budget h hd hL (by norm_num) le_rfl (by norm_num) (sqMean_nn _) hm

end Fire
end LogRank.Square.Fast.Brook
