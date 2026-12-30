module

public import LogRank.BasinActual

/-! Absolute scale for the filtered differential operator over the expanded degree range. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook

open Finset Real
open scoped Classical
open Equiv Matrix Jet Compression
open scoped ComplexConjugate
open Fire
variable {Z : Type} [Fintype Z] {D d N : ℕ} {u : Coef Z D} {L s t : ℝ}

private theorem window_abs {x y X Y : ℝ} (hx : |x| ≤ X * Y)
    (hy : |y| ≤ ((2:ℝ)^160)⁻¹ * X * Y) (hp : 0 ≤ X) (hq : 0 ≤ Y) :
    |x+y| ≤ 4 * X * Y := by
  have ht : ((2:ℝ)^160)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have hu := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht hp) hq
  linarith only [abs_add_le x y,hx,hy,hu,mul_nonneg hp hq]

/-- A linear increase in the scale parameter permits one further window. -/
theorem fire_estimate_windows (hu : central u) (hd : 0 < d) (hL : 0 < L)
    (p : ℕ) (hs : 2 ≤ windowScale L p)
    (hm : (d:ℝ) ≤ ((windowScale L p)^2)^(16^(p+1)))
    (ht : t ≤ bandTime (N+1)) :
    FireEstimate u d L N t := by
  constructor
  · intro Y H hy hh
    dsimp only
    rw [fire_eq _ _ _ _ _ _ hh,add_sub_cancel_left]
    exact window_actual_sum hu hd hL p hs hm ht hy hh
  intro Y H hy hh
  dsimp only
  rw [fire_eq _ _ _ _ _ _ hh,bracket_add_right]
  have hv (i : Key Z D) : |timeV u N t i| ≤ 1 := by
    rw [timeV,abs_of_pos (V_pos _ _)]
    exact V_le_one _ _
  exact window_abs (leading_le (b := timeB u N t) (g := timeG u N t) hd
    hv (fun _ => (b_pos _ _).le) (fun _ => b_le_g _ _) hy hh)
    (window_actual_sum hu hd hL p hs hm ht hy hh)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

theorem fire_estimate_sharp (hu : central u) (hd : 2 ≤ d) (hL : (2:ℝ)^6400 ≤ L)
    (hpow : (d:ℝ) ≤ L^2048) (_ht₀ : 0 ≤ t) (ht : t ≤ bandTime (N+1)) :
    FireEstimate u d L N t := by
  obtain ⟨hs,hm⟩ := window_room hL hpow
  exact fire_estimate_windows hu (by omega) (lt_of_lt_of_le (by positivity) hL)
    2 hs hm ht

end LogRank.Square.Fast.Brook
