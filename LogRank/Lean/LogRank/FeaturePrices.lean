module

public import LogRank.CodeWords

/-! Compensate exactly for the factorial in the feature weights. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Rounds

open Finset Matrix Real Filter
variable {I X Y Z L : Type} {b n k d t m c r j : ℕ}

open Jet Compression
open scoped Classical
variable {V V' : Type} [Fintype Z] [Fintype I] [Fintype V] [Fintype V']
    {z : X → Z → ℝ} {z' : X → V → ℝ} {z'' : X → V' → ℝ}
    {T U : X → Finset Y}


def pay (f : Key Z k → ℝ) (w : Key Z k) : ℝ := √(costWord w) * f w

theorem pay_cost (f : Key Z k → ℝ) : en (pay f) ≤ (k.factorial:ℝ) * en f := by
  rw [en_sum,en_sum,Finset.mul_sum]
  apply sum_le_sum
  intro w _
  rw [pay,mul_pow,Real.sq_sqrt (cost_pos w).le]
  exact mul_le_mul_of_nonneg_right (cost_le w) (sq_nonneg _)

omit [Fintype Z] in
theorem recover_weight (w : Key Z k) : √(1 / costWord w) * √(costWord w) = 1 := by
  have hp := cost_pos w
  rw [← Real.sqrt_mul (by positivity),div_mul_cancel₀ _ hp.ne',Real.sqrt_one]

theorem exact_feature (e : Z ≃ V) (z : X → Z → ℝ) (x i : X) (f : Key Z k → ℝ) :
    (Angle.features (relabel e z) 1 x (k+1) *ᵥ place (codeWord e k) (pay f)) i =
      Jet.eval (z i-z x) ⬝ᵥ f := by
  rw [mulVec,dot_place,dotProduct,dotProduct]
  refine sum_congr rfl fun w _ => ?_
  rw [Function.comp_apply,code_feature,pay,mul_mul_mul_comm,recover_weight,one_mul]

end LogRank.Rounds
