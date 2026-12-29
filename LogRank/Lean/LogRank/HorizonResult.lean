module

public import LogRank.HorizonMany
public import LogRank.CoupledAsym

/-! The shorter schedule yields a protocol at the same all-table upper bound. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Horizon

open Grade
open Finset Matrix Jet Moment
open scoped Classical
variable {X Y Z I L V : Type} {d k G B t b r n : ℕ}


open LogRankConjecture Rounds
variable {m v : ℕ} [Fintype X] [Fintype Y] {g : X → Y → Bool}
set_option exponentiation.threshold 70000

theorem protocol (hv : (2*(m+1)+2)^65536 ≤ v)
    (hb : b = v^(m+1)) (hr : (bitMatrix g).rank ≤ b^m) : Computes g (b^8500) := by
  have hk : 1 ≤ m+1 := by omega
  have h₁ : 32 ≤ b := budget_base hk (budget_relax hv) hb
  have hp : 2 ≤ b := by omega
  have hmin : 32 ≤ b^1201 := h₁.trans (by
    simpa using Nat.pow_le_pow_right (by omega : 0 < b) (by decide : 1 ≤ 1201))
  have hm : m ≤ b := (by omega : m ≤ 2*(m+1)).trans
    ((budget_horizon (budget_relax hv)).trans (budget_param hk hb))
  apply Computes.weaken _ (cost_to_cap hp)
  apply Angle.rich_lists_protocol hmin (height_to_cap hp hm hr)
  intro l r
  exact Or.inl (Horizon.rich hv hb ((rank_pullInputs g l r).trans hr))

theorem power_bound (hm : 1 ≤ m) (hr : (m+1)^(393216*m^2) ≤ (commMatrix g).rank) :
    detCommComplexity g ^ m ≤ (commMatrix g).rank ^ 17000 := by
  rw [matrix_eq] at hr ⊢
  exact coupled_power (fun _ _ _ hv hl => (Horizon.protocol hv rfl hl).cost_le) hm hr

theorem uniform (g : X → Y → Bool) :
    let J := 1+Real.log (((commMatrix g).rank:ℝ)+1)
    (detCommComplexity g : ℝ) ≤ Real.exp (21335000 * Real.sqrt (J*(1+Real.log J))) := by
  rw [matrix_eq]
  exact coupled_real (fun _ _ _ hv hl => (Horizon.protocol hv rfl hl).cost_le)
    (computes_rank_succ g).cost_le

end LogRank.Horizon
