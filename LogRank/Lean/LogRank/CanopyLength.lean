module

public import LogRank.CanopyOrder

/-! A square root bound for the number of tensor factors. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Canopy

open Finset Real
open scoped Classical
open Matrix Moment Compression
variable {H J X Y Z : Type} [Fintype H] [Fintype J] [Fintype Z]
    {U V : Finset X} {T W : Finset Y} {K : ℕ} {c R δ L : ℝ}


open LogRankConjecture
variable {f : X → Y → Bool} {x : X → H → ℝ} {y : Y → H → ℝ}
variable {k n d e g p q m : ℕ}

variable {r a b : ℕ}

set_option exponentiation.threshold 500000

theorem length_bound {N : ℝ} (hk : 2 ≤ (K:ℝ)) (hpos : 0 < N)
    (hN : N ≤ 2*(K:ℝ)^2000) (hJ : √(log ((r:ℝ)+1)) ≤ log N)
    (hq : (q:ℝ)*log K ≤ 2*log ((r:ℝ)+1)) :
    (q:ℝ) ≤ 4002 * √(log ((r:ℝ)+1)) := by
  have hl : 0 < log (K:ℝ) := Real.log_pos (by linarith)
  have hu := log_le_log hpos hN
  rw [Real.log_mul (by norm_num) (by positivity),log_pow,Nat.cast_ofNat] at hu
  have h₂ := Real.log_le_log (by norm_num) hk
  have h0 : 0 ≤ log ((r:ℝ)+1) := Real.log_nonneg (by simp)
  apply le_of_mul_le_mul_right _ hl
  have hx := mul_le_mul_of_nonneg_left
    (show √(log ((r:ℝ)+1)) ≤ 2001 * log (K:ℝ) by linarith only [hu,h₂,hJ])
      (Real.sqrt_nonneg (log ((r:ℝ)+1)))
  rw [Real.mul_self_sqrt h0] at hx
  linarith only [hq,hx]

end LogRank.Canopy
