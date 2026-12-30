module

public import LogRank.BrookFireSplit
public import LogRank.BrookFireBudget

/-! Pay for strong outputs by their actual load and for light inputs by the ambient degree. -/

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

variable {g : I → ℝ} {s : ℝ} {Y : FieldOf I}

theorem load_nonnegative (hg : ∀ i, 0 ≤ g i) (d : ℕ) (Y : FieldOf I) :
    0 ≤ load d g Y :=
  sum_nonneg fun i _ => mul_nonneg (hg i) (sqMean_nn _)

theorem base_reward (hg : ∀ i, 0 ≤ g i) (hs : 1 ≤ s) (d : ℕ) (Y : FieldOf I) :
    2*sqMean d Y ≤ 4096*s^2 * (sqMean d Y + load d g Y) := by
  have he : 2 ≤ 4096*s^2 := by linarith only [one_le_pow₀ (n := 2) hs]
  exact mul_le_mul he (le_add_of_nonneg_right (load_nonnegative hg d Y))
    (sqMean_nn _) (by positivity)

theorem light_reward (hd : 0 < d) (hg : ∀ i, 0 ≤ g i)
    (hs : 1 ≤ s) (hy : Within d Y) :
    (d:ℝ)⁻¹ * (∑ i, sqMean d (part i Y)) ≤
      4096*s^2 * (sqMean d Y + load d g Y) := by
  refine le_trans ?_ (base_reward hg hs d Y)
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  rw [inv_mul_le_iff₀ hd']
  refine (grad_le hy le_rfl).trans (mul_le_mul_of_nonneg_left ?_ hd'.le)
  linarith only [sqMean_nn (N := d) Y]

theorem above_reward (hg : ∀ i, 0 ≤ g i) (hs : 1 ≤ s) (d : ℕ) (Y : FieldOf I) :
    2*(∑ i ∈ active (s^2) g, sqMean d (part i Y)) ≤
      4096*s^2 * (sqMean d Y + load d g Y) := by
  have hs' : 0 < s := by linarith only [hs]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left (sqMean_nn (N := d) Y)) (by positivity))
  unfold load
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (Finset.sum_le_univ_sum_of_nonneg (s := active (s^2) g)
      (fun i => mul_nonneg (hg i) (sqMean_nn (N := d) (part i Y)))) (by positivity))
  rw [Finset.mul_sum,Finset.mul_sum]
  refine sum_le_sum fun i hi => ?_
  have h := (div_le_iff₀ (show 0 < 1024*s^2 by positivity)).mp (mem_filter.mp hi).2
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith only [h]) (sqMean_nn _)

end Fire
end LogRank.Square.Fast.Brook
