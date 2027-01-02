module

public import LogRank.IrisClock
public import LogRank.IrisWide
public import LogRank.AxisFlow

/-! A fixed shift of the primary observation time suffices to pay for its initial normalization. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Iris

open Finset Matrix Jet Compression Moment Square Square.Fast Brook
open scoped Classical
open Real
variable {Z L H : Type} [Fintype Z] [Fintype L] [Fintype H]
    {d N j : ℕ} {u g : Coef Z d}
    {A : Matrix (Key Z d) L ℝ} {B : Matrix (Key Z d) H ℝ}
    {P Q₀ : Op Z d} {α r κ₀ κ₁ ε δ s : ℝ}

open Sobolev
variable {m n : ℕ}

theorem clock_later (hu : 1 ≤ (16:ℝ)^m * κ₀) (hk : 0 < κ₀)
    (hj : j ≤ N) (hm : N+m ≤ n)
    (i : Key Z d) (hi : band u N i ≤ j) :
    AxisFlow.clock (kernel u) 1 κ₀ n i ≤ j+m := by
  rw [← AxisFlow.unscaled_clock] at hi
  rw [AxisFlow.clock_le _ _ hk (by omega)]
  apply le_trans _ ((AxisFlow.clock_le _ _ zero_lt_one hj i).mp hi)
  rw [AxisFlow.cutoff,AxisFlow.cutoff,Nat.one_mul,Nat.one_mul,mul_one,pow_add,mul_assoc]
  exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity)
    (le_mul_of_one_le_right (by positivity) hu) 2)

theorem clock_prefix (hc : central u) (hd : 1 ≤ d)
    (hu : 1 ≤ (16:ℝ)^m * κ₀) (hk : 0 < κ₀)
    (hj : j ≤ N) (hm : N+m ≤ n)
    (hr : r^2 = d*α^2) (ha : 1 ≤ α)
    (B : Matrix (Key Z d) H ℝ) (κ₁ : ℝ) (g : Coef Z d) :
    let l := schedule (kernel u) B κ₀ κ₁ n
    let t := bandTime (j+m)
    en ((Arc.stem Z d * Arc.G u N j)ᵀ *ᵥ g) ≤
      4 * ((2:ℝ)^(12*d) *
        sqMean d (field g r (Q u) (AxisFlow.axes B) (weights n l t) (tones l t))) := by
  intro l t
  apply wide_prefix hd hc hj (AxisFlow.axes_right_of B)
    (weights_ok l (bandTime_mono (by omega))) (tones_ok l t) hr ha _ g
  intro i hi
  exact W_at_band _ (clock_later hu hk hj hm i hi)

end LogRank.Iris
