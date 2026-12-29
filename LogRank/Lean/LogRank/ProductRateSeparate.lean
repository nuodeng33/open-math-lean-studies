module

public import LogRank.ProductRateGap

/-! A sufficient spectral lower bound and the two-dimensional fourth-moment upper bound cannot hold together. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.ProductRate

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Real JointPick PairLaw PairEstimate
variable {a b c e p θ δ t μ : ℝ}

set_option exponentiation.threshold 2000

theorem collision (hk : 64 ≤ k) (ha : 0 < a) (hb : 0 < b) (hp : 0 < p)
    (hedge : p*(portion k)^2/64 ≤ c)
    (hu : t ≤ a*b*p^3*step k^20)
    (hl : a*b*c^3 ≤ (2*((k:ℝ)+1))*(2*((k:ℝ)+1))*t) : False := by
  have h₀ := pow_le_pow_left₀ (by positivity) hedge 3
  have h₁ := mul_le_mul_of_nonneg_left h₀ (mul_nonneg ha.le hb.le)
  have h₂ := mul_le_mul_of_nonneg_left hu (sq_nonneg (2*((k:ℝ)+1)))
  have h₃ := mul_lt_mul_of_pos_left (strict hk) (show 0 < a*b*p^3 by positivity)
  linarith only [h₁,h₂,h₃,hl]

theorem data (hk : 64 ≤ k) (ha : tiny k ≤ a) (hb : tiny k ≤ b)
    (hu : a ≤ 1) (hp : threshold k ≤ p) (hd : p ≤ 1/2) :
    Parameters (step k) (err k) a b p (tiny (level k)) :=
  ⟨step_pos hk,step_small hk,rfl,(tiny_pos _).trans_le ha,(tiny_pos _).trans_le hb,
    (tiny_pos (k+2)).trans_le hp,hu,hd.trans (by norm_num),(tiny_pos _).le,room hk ha hb hp,
    tiny_err hk⟩

end LogRank.ProductRate
