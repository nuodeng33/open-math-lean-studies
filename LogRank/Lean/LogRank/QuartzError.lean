module

public import LogRank.QuartzWeights

/-! Sum over the number of residual positions after the second expansion. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Quartz

open Finset Match Matrix
variable {g p a : ℕ} {I : Finset (Fin g)}
variable {H L : Type} [Fintype H] [Fintype L]
    {v : H → ℝ} {w : L → ℝ} {B E : Matrix H L ℝ}

omit [Fintype H] [Fintype L] in
private theorem regroup (h : B = E + vecMulVec v w) (I : Finset (Fin g))
    (p : ℕ) (z : Words H L g) :
    remainder v w B E I p z =
      ∑ j ∈ range (I.card+1), ∑ x ∈ layer I p j, summand v w E I x z := by
  have hs (x) (hx : x ∈ omitted I p) : (support I x).card ∈ range (I.card+1) :=
    mem_range.mpr (Nat.lt_succ_of_le (support_card hx).2)
  rw [remainder_expansion h,← sum_fiberwise_of_maps_to hs]
  rfl

theorem grouped_error (hv : v ⬝ᵥ v = 1) (hw : w ⬝ᵥ w = 1)
    (h : B = E + vecMulVec v w) (he : Eᵀ *ᵥ v = 0) (hf : E *ᵥ w = 0)
    (hE : Contract Eᵀ) (hS : mMass E ≤ (a:ℝ))
    (hg : 128 * I.card ≤ g) (hm : I.card + 1 ≤ 2^(2*a))
    (hp : a ≤ I.card - p) :
    mass (remainder v w B E I p) ≤ 1/2^a := by
  rw [funext (regroup h I p)]
  apply (mass_sum_le (range (I.card+1))
    (fun j z => ∑ x ∈ layer I p j, summand v w E I x z)
    (fun j _ => layer_bound hv hw he hf hE hS hg hp j)).trans
  rw [card_range]
  have hm' : ((I.card+1:ℕ):ℝ) ≤ (2:ℝ)^(2*a) := by exact_mod_cast hm
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hm' 2)
    (by positivity : (0:ℝ) ≤ (1/512:ℝ)^a)).trans
  rw [pow_mul,← pow_mul,Nat.mul_comm a 2,pow_mul,← mul_pow,← _root_.one_div_pow]
  exact pow_le_pow_left₀ (by positivity) (by norm_num) _

end LogRank.Quartz
