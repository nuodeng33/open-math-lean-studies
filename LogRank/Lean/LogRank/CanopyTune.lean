module

public import LogRank.CanopyProducts

/-! The finite depth and norm thresholds for iteration on the same labels. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Canopy

open Finset Real
open scoped Classical
open Matrix Moment Compression
variable {H J X Y Z : Type} [Fintype H] [Fintype J] [Fintype Z]
    {U V : Finset X} {T W : Finset Y} {K : ℕ} {c R δ L : ℝ}


variable {k n d e g p q m : ℕ}

variable {x : X → H → ℝ}

def productScale (K n : ℕ) : ℝ := 4 * (K:ℝ)^8000 * ((K:ℝ)^2400)^n

theorem room (hk : 1 ≤ (K:ℝ)) (hc : 0 < c)
    (hs : productScale K n * c^2 ≤ 1) :
    (K:ℝ)^4000 ≤ radius K c ∧
    (K:ℝ)^4000 * ((K:ℝ)^2400)^n ≤ radius K c * (K:ℝ)^2400 := by
  have hp : 0 < (K:ℝ) := by linarith
  have he : (K:ℝ)^4000 * ((K:ℝ)^2400)^n ≤ radius K c := by
    rw [radius,le_div_iff₀ (by positivity)]
    unfold productScale at hs
    rw [show (8000:ℕ) = 4000+4000 by decide,pow_add] at hs
    exact le_trans (le_of_eq (by ring)) hs
  exact ⟨le_trans (le_mul_of_one_le_right (by positivity)
    (one_le_pow₀ (one_le_pow₀ hk))) he,
      he.trans (le_mul_of_one_le_right (by unfold radius;positivity) (one_le_pow₀ hk))⟩

theorem cost_small (hk : 16 ≤ (K:ℝ)) (hm : m ≤ K) (U : Finset X) :
    cost U K m ≤ (U.card:ℝ) * exp (-(K:ℝ)^5999) := by
  have hk₀ : 1 ≤ (K:ℝ) := by linarith
  have h1 : log 3 ≤ 2 := by
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)]
  have h2 : (m:ℝ) * log 3 ≤ 2 * (K:ℝ)^5999 := by
    rw [mul_comm]
    exact mul_le_mul h1 ((Nat.cast_le.mpr hm).trans (le_self_pow₀ hk₀ (by decide)))
      (Nat.cast_nonneg _) (by norm_num)
  rw [cost,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [← Real.exp_log (by norm_num : (0:ℝ) < 3),← Real.exp_natCast_mul,← exp_add,exp_le_exp,
    show (K:ℝ)^6000 = (K:ℝ) * (K:ℝ)^5999 by rw [pow_succ']]
  linarith only [h2,mul_le_mul_of_nonneg_right
    (by linarith : 3 ≤ (K:ℝ)) (show 0 ≤ (K:ℝ)^5999 by positivity)]

end LogRank.Canopy
