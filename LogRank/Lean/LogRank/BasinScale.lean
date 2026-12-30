module

public import LogRank.BrookFire

/-! A linear number of window widths buys a doubly exponential degree range. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook

open Finset Real
open scoped Classical
open Equiv Matrix Jet Compression
open scoped ComplexConjugate
namespace Fire

variable {d : ℕ} {L : ℝ}

def windowScale (L : ℝ) (p : ℕ) := L / (2^200*((p:ℝ)+1))

theorem window_sum_fee (hL : 0 < L) (p : ℕ) (hS : 2 ≤ windowScale L p)
    (d : ℕ) : (∑ n ∈ range d, (2*(p:ℝ)+3) * fee L (windowScale L p) (n+1)) ≤
      ((2:ℝ)^160)⁻¹ := by
  have he : windowScale L p * ((p:ℝ)+1) = L/2^200 := by
    rw [windowScale,← div_div,div_mul_cancel₀ _ (by positivity)]
  have hs : 1 ≤ L/2^200 := by
    rw [← he]
    exact one_le_mul_of_one_le_of_one_le (by linarith only [hS]) (by simp)
  refine le_trans ?_ (sum_fee hL hs d)
  refine sum_le_sum fun n _ => ?_
  rw [← he,fee,fee]
  have hm : 2*(p:ℝ)+3 ≤ 3*((p:ℝ)+1) := by
    linarith only [show 0 ≤ (p:ℝ) by positivity]
  have hu : 0 ≤ windowScale L p := by linarith only [hS]
  refine (mul_le_mul_of_nonneg_right hm (by positivity :
    0 ≤ 64 * windowScale L p * (64/L)^(n+1))).trans_eq ?_
  ring

theorem window_room (hL : (2:ℝ)^6400 ≤ L) (hd : (d:ℝ) ≤ L^2048) :
    2 ≤ windowScale L 2 ∧ (d:ℝ) ≤ ((windowScale L 2)^2)^(16^(2+1)) := by
  have h : ((2:ℝ)^200*((2:ℕ)+1:ℝ))^2 ≤ L := by
    refine le_trans ?_ hL
    have hp : ((2:ℕ)+1:ℝ) ≤ 2^2 := by norm_num
    refine le_trans (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ (2:ℝ)^200)) 2) ?_
    rw [← pow_add,← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by decide)
  have hL' : 1 ≤ L := (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)).trans hL
  have hs : L ≤ (windowScale L 2)^2 := by
    rw [windowScale,div_pow,le_div_iff₀ (by positivity),sq L]
    exact mul_le_mul_of_nonneg_left h (zero_le_one.trans hL')
  refine ⟨?_,hd.trans ((pow_le_pow_left₀ (zero_le_one.trans hL') hs _).trans ?_)⟩
  · apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by unfold windowScale; positivity)
    exact ((pow_le_pow_right₀ (by norm_num) (by decide : 2 ≤ 6400)).trans hL).trans hs
  exact pow_le_pow_right₀ (hL'.trans hs) (by decide)

end Fire
end LogRank.Square.Fast.Brook
