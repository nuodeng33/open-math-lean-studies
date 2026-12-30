module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A tunable additive error in the binary entropy bound. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Photon

open Real

private theorem smaller_branch {p q θ : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hs : p + q = 1)
    (hle : p ≤ q) (ht : 0 < θ) (ht' : θ ≤ 1) :
    p * log (1/p) + q * log (1/q) ≤ 2 * log (1/θ) * p * q + θ := by
  have h₁ := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos ht hp)) hp.le
  have h₂ := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos one_pos hq)) hq.le
  rw [mul_sub,mul_div_cancel₀ _ hp.ne',mul_one,log_div ht.ne' hp.ne'] at h₁
  rw [mul_sub,mul_div_cancel₀ _ hq.ne',mul_one] at h₂
  have h₃ := log_nonneg ((one_le_div ht).mpr ht')
  have h₄ : p ≤ 2 * p * q := by
    rw [mul_assoc,mul_left_comm]
    exact le_mul_of_one_le_right hp.le (by linarith only [hle,hs])
  calc
    _ ≤ p * log (1/θ) + θ := by
      rw [one_div p,log_inv,one_div θ,log_inv]
      linarith only [h₁,h₂,hs]
    _ ≤ _ := by
      rw [show 2 * log (1/θ) * p * q = 2 * p * q * log (1/θ) by ring]
      exact add_le_add (mul_le_mul_of_nonneg_right h₄ h₃) le_rfl

theorem binary_linear_sharp {p θ : ℝ}
    (hp : 0 < p) (hp' : p < 1) (ht : 0 < θ) (ht' : θ ≤ 1) :
    p * log (1/p) + (1-p) * log (1/(1-p)) ≤ 2 * log (1/θ) * p * (1-p) + θ := by
  have hq := sub_pos.mpr hp'
  rcases le_total p (1-p) with h|h
  · exact smaller_branch hp hq (by ring) h ht ht'
  rw [add_comm, mul_right_comm (2 * log (1/θ)) p (1-p)]
  exact smaller_branch hq hp (by ring) h ht ht'

theorem binary_linear {p θ : ℝ}
    (hp : 0 < p) (hp' : p < 1) (ht : 0 < θ) (ht' : θ ≤ 1) :
    p * log (1/p) + (1-p) * log (1/(1-p)) ≤ 2 * (1+log (1/θ)) * p * (1-p) + θ := by
  apply (binary_linear_sharp hp hp' ht ht').trans
  linarith only [mul_nonneg hp.le (sub_nonneg.mpr hp'.le)]

end LogRank.Photon
