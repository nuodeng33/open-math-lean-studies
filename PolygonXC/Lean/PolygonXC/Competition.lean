module

public import PolygonXC.Chain
public import PolygonXC.One
public import PolygonXC.LowerMenu

/-! The finite rank-three and compact-curve applications of the same chain estimate. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace PolygonXC.Dictionary
open Filter
open scoped Topology

/-- Worst-case bounds for finite column menus at real rank at most three. -/
theorem rank_three {m j r : ℕ} [NeZero m] (hj : 1 ≤ j) :
    (∀ k : ℕ, m ≤ j*k → 168 * Real.sqrt k + 5 ≤ r → Universal m r j) ∧
    (Universal m r j → 8*m ≤ j*(r+3)^2) := by
  refine ⟨fun k hk hr => sufficient (by norm_num : (0:ℝ) < 84) Blocks.chain_bound hj hk ?_,
    generic_necessary hj⟩
  simpa only [show (2 : ℝ) * 84 = 168 by norm_num] using hr

/-- For one continuous family of targets all finite budgets are compared with
fully adaptive choice. Width one shows convergence without finite stabilization. -/
theorem curve_profile (n : ℕ) [NeZero n] (hn : 2 ≤ n) :
    ∃ t : Fin n → ℝ, StrictMono t ∧ AlgebraicIndependent ℚ t ∧
      IsCompact (curve t) ∧
      (∀ r : ℕ, 1 ≤ r → curveLimit t r = 0 ∧ Tendsto (curveErr t r) atTop (𝓝 0)) ∧
      (∀ j : ℕ, 1 ≤ j → 0 < curveErr t 1 j) ∧
      (∀ r j : ℕ, 1 ≤ j → j*(r+3)^2 < 4*n → 0 < curveErr t r j) ∧
      (∀ r j k : ℕ, 1 ≤ j → n ≤ j*k → 84 * Real.sqrt k + 6 ≤ r → curveErr t r j = 0) := by
  obtain ⟨t,ht,hi⟩ := increasing_independent_exists n
  exact ⟨t,ht,hi,compact_curve t,fun _ hr => ⟨curve_adaptive ht hr,curve_convergence ht hr⟩,
    fun _ hj => width_one_positive hn ht hj,
    fun _ _ hj hr => curve_positive ht hi hj hr,
    fun _ _ _ hj hk hr => exact_curve ht (by norm_num) Blocks.chain_bound hj hk hr⟩

end PolygonXC.Dictionary
