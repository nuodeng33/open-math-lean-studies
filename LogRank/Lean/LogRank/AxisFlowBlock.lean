module

public import LogRank.AxisFlowRotate

/-! A whole high-input, low-output block pays the same price as its nearest pair of slots. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.AxisFlow

open Finset Matrix Jet Compression Square Square.Fast Square.Fast.Brook Real
open scoped Classical
variable {I J Z : Type} [Fintype I] [Fintype J] [Fintype Z]
    {V : Matrix I J ℝ} {F : Matrix I I ℝ}
    {a N i o h : ℕ} {κ t n : ℝ}

theorem block_price (ha : a = 1 ∨ a = 2) (hk : 0 < κ) (i o : ℕ) :
    8*((16:ℝ)^(2*a) * cutoff a κ i) * (cutoff a κ o)⁻¹ ≤
      2^19 * ((16:ℝ)^o / 16^i)^(2*a) := by
  rw [← mul_assoc, mul_assoc (8 * (16:ℝ)^(2*a)),cutoff_ratio a i o hk]
  exact mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left (power_cap ha) (by norm_num : (0:ℝ) ≤ 8)).trans
    (by norm_num)) (by positivity)

theorem block_turn [DecidableEq I] {M : Matrix I (I × I) ℝ} (hv : Helio.Rotation V M)
    (ha : a = 1 ∨ a = 2) (hk : 0 < κ) (hm : κ^2 * Angle.mass V ≤ 1)
    (ho : o ≤ N) (S T : Finset I)
    (hs : ∀ k ∈ S, i ≤ clock V a κ N k) (ht : ∀ k ∈ T, clock V a κ N k ≤ o) :
    let O := axes V
    Cost (Exchange.turn (Helio.mask T * (Oᵀ * M * kronecker O O) *
      kronecker (Helio.mask S) (1 : Matrix I I ℝ))) (2^19 * ((16:ℝ)^o / 16^i)^(2*a)) := by
  intro O
  have h := cutoff_pos a hk i
  refine (hv.axes S T (by positivity : 0 ≤ (16:ℝ)^(2*a) * cutoff a κ i)
    (cutoff_pos a hk o) ?_ ?_).weaken (block_price ha hk i o)
  · intro k hu
    exact (axis_upper a N hk hm k).trans
      (mul_le_mul_of_nonneg_left (cutoff_anti a hk (hs k hu)) (by positivity))
  · exact fun k hu => (clock_le V a hk ho k).mp (ht k hu)

end LogRank.AxisFlow
