module

public import LogRank.AxisFlowUpper

/-! A full reverse estimate for the measured slabs, with twice the exponent on the second copy. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.AxisFlow

open Finset Matrix Jet Compression Square Square.Fast Square.Fast.Brook Real
open scoped Classical
variable {I J Z : Type} [Fintype I] [Fintype J] [Fintype Z]
    {V : Matrix I J ℝ} {F : Matrix I I ℝ}
    {a N i o h : ℕ} {κ t n : ℝ}

theorem cutoff_ratio (a i o : ℕ) (hk : 0 < κ) :
    cutoff a κ i * (cutoff a κ o)⁻¹ = ((16:ℝ)^o / 16^i)^(2*a) := by
  rw [cutoff,cutoff,inv_inv,div_pow,Nat.mul_comm a i,Nat.mul_comm a o,
    Nat.mul_comm 2,pow_mul (16:ℝ) i,pow_mul (16:ℝ) o,
    pow_mul ((16:ℝ)^o),pow_mul ((16:ℝ)^i)]
  field_simp

theorem rotation_price (ha : a = 1 ∨ a = 2) (hk : 0 < κ)
    (hm : κ^2 * Angle.mass V ≤ 1) (i o : ℕ) :
    8*Helio.ceiling V (cutoff a κ) i * (cutoff a κ o)⁻¹ ≤
      2^19 * ((16:ℝ)^o / 16^i)^(2*a) := by
  have hp := cutoff_pos a hk o
  apply le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (ceiling_le a i hk hm) (by norm_num : (0:ℝ) ≤ 8))
    (inv_pos.mpr hp).le)
  rw [← mul_assoc, mul_assoc (8 * (16:ℝ)^(2*a)),cutoff_ratio a i o hk]
  exact mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left (power_cap ha) (by norm_num : (0:ℝ) ≤ 8)).trans
    (by norm_num)) (by positivity)

theorem rotation [DecidableEq I] {M : Matrix I (I × I) ℝ} (hv : Helio.Rotation V M)
    (ha : a = 1 ∨ a = 2) (hk : 0 < κ) (hm : κ^2 * Angle.mass V ≤ 1)
    (hi : i ≤ N+1) (ho : o ≤ N) :
    let f := clock V a κ N
    let O := axes V
    Cost (Exchange.turn (exactBand f o * (Oᵀ * M * kronecker O O) *
      kronecker (exactBand f i) (1 : Matrix I I ℝ))) (2^19 * ((16:ℝ)^o / 16^i)^(2*a)) :=
  (hv.slot_turn (cutoff_anti a hk) (cutoff_pos a hk) hi ho).weaken
    (rotation_price ha hk hm i o)

theorem band_turn {V : Matrix (Key Z h) J ℝ}
    (hv : Helio.Rotation V (product Z h))
    (ha : a = 1 ∨ a = 2) (hk : 0 < κ) (hm : κ^2 * Angle.mass V ≤ 1)
    (hi : i ≤ N+1) (ho : o ≤ N) :
    let f := clock V a κ N
    Cost (Exchange.turn (exactBand f o * changeProduct (axes V) *
      kronecker (exactBand f i) (1 : Op Z h))) (2^19 * ((16:ℝ)^o / 16^i)^(2*a)) :=
  rotation hv ha hk hm hi ho

end LogRank.AxisFlow
