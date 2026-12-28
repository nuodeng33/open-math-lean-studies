module

public import LogRank.DeepProtocol
public import LogRank.LongAsymptotic

/-! Uniform bounds for the original binary protocol depth in terms of the actual real bit rank. -/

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



open LogRankConjecture
variable [Fintype X] [Fintype Y] {g : X → Y → Bool}

set_option exponentiation.threshold 20000

theorem deep_power (hm : 1 ≤ m) (hr : 2^(262144*m^4) ≤ (commMatrix g).rank) :
    detCommComplexity g ^ m ≤ (commMatrix g).rank ^ 17000 := by
  rw [matrix_eq] at hr ⊢
  exact long_power (fun _ _ _ hv hl => (deep_protocol hv rfl hl).cost_le) hm hr

theorem deep_uniform (g : X → Y → Bool) :
    (detCommComplexity g : ℝ) ≤
      Real.exp (782000 * (1+Real.log (((commMatrix g).rank:ℝ)+1)) ^ ((3:ℝ)/4)) := by
  rw [matrix_eq]
  exact long_real (fun _ _ _ hv hl => (deep_protocol hv rfl hl).cost_le)
    (computes_rank_succ g).cost_le

end LogRank.Rounds
