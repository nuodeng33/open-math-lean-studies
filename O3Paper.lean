module

public import SampleGap
public import QEOutput
public import RankEnd
public import TrialTriangle
public import TrialMixed
public import TrialCross
public import TrialTwo
public import TiltGap

@[expose] public section

noncomputable section
open Set Filter MeasureTheory Topology
open scoped RealInnerProductSpace
namespace Dictionary

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {m : ℕ} {U : Dict E m} {y : E} {z : Code m} {lam : ℝ}

/-- The scalar problem before passing to the code infimum.
Here `t` is the ℓ¹ mass of any feasible code. -/
theorem scalar_minimum {r : ℝ} (hl : 0 < lam) (hr : 0 ≤ r) :
    IsLeast ((fun t : ℝ => max (r-t) 0 ^ 2 / 2 + lam*t) '' Ici 0)
      (radial lam r) := by
  constructor
  · refine ⟨max (r-lam) 0, mem_Ici.mpr (le_max_right _ _), ?_⟩
    dsimp only
    by_cases h : r ≤ lam
    · rw [radial_low h,max_eq_right (sub_nonpos.mpr h),sub_zero,max_eq_left hr]
      ring
    rw [radial_high (le_of_not_ge h),max_eq_left (sub_nonneg.mpr (le_of_not_ge h)),
      sub_sub_cancel,max_eq_left hl.le]
    ring
  rintro _ ⟨t,ht,rfl⟩
  change 0 ≤ t at ht
  have he : (r-t)+t ≤ max (r-t) 0 + t := by
    linarith [le_max_left (r-t) (0:ℝ)]
  by_cases h : r ≤ lam
  · rw [radial_low h]
    nlinarith [sq_nonneg (max (r-t) 0-r)]
  rw [radial_high (le_of_not_ge h)]
  nlinarith [sq_nonneg (max (r-t) 0-lam)]

theorem projected_residual {d : ℝ} (hd : 0 ≤ d) (hz : 0 ≤ z)
    (h : ∀ i, 0 < z i → ⟪direction y,(U i:E)⟫ ≤ d) :
    max (‖y‖-d*mass z) 0 ≤ ‖y-fit U z‖ := by
  refine max_le ?_ (norm_nonneg _)
  rcases (norm_nonneg y).eq_or_lt with hy|hy
  · rw [← hy]
    exact (sub_nonpos.mpr (mul_nonneg hd (mass_nonneg hz))).trans (norm_nonneg _)
  have hi : ⟪direction y,fit U z⟫ ≤ d*mass z := by
    rw [fit,inner_sum,mass,Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [real_inner_smul_right,mul_comm d]
    rcases (show 0 ≤ z i from hz i).eq_or_lt with h0|h0
    · rw [← h0,zero_mul,zero_mul]
    exact mul_le_mul_of_nonneg_left (h i h0) h0.le
  have hv := cs (direction y) (y-fit U z)
  rw [inner_sub_right,real_inner_comm y (direction y),dir_inner hy,dir_norm hy] at hv
  linarith

theorem dual_projection (hl : 0 < lam) (hz : Minimizes lam y U z) :
    Feasible lam U (y-fit U z) ∧
    ∀ v : E, Feasible lam U v → ‖y-(y-fit U z)‖ ≤ ‖y-v‖ := by
  refine ⟨(kkt hl hz).1,fun v hv => ?_⟩
  have h := (dual_le_loss (y:=y) hl hv).trans_eq (dual_eq hl hz).symm
  unfold dual at h
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [norm_sub_sq_real,norm_sub_sq_real y v,real_inner_comm v y,
    real_inner_comm (y-fit U z) y]
  linarith

#print axioms scalar_minimum
#print axioms projected_residual
#print axioms radial_bound
#print axioms directional_bound
#print axioms directional_gap
#print axioms radial_iff
#print axioms low_unique
#print axioms used_on_ray
#print axioms radial_residual_iff
#print axioms required_open
#print axioms optimal_exists
#print axioms unique_fit
#print axioms kkt_iff
#print axioms finite_activity
#print axioms excess_activity
#print axioms gaussian_corollary
#print axioms sharp_padding
#print axioms finite_recovery
#print axioms finite_merge
#print axioms independent_optimum
#print axioms accept_exists
#print axioms accept_minimizes
#print axioms accept_value
#print axioms truncated_moments
#print axioms dual_projection
#print axioms loss_lipschitz
#print axioms recover_lip
#print axioms merge_lip
#print axioms scheme_exists
#print axioms theorem_two
#print axioms recover_full
#print axioms merge_full
#print axioms QE.recovery_region
#print axioms QE.merge_region
#print axioms QE.attained_region
#print axioms QE.finite_decisions
#print axioms QE.algebraic_minimum
#print axioms QE.exact_output
#print axioms Trials.physical
#print axioms Trials.Triangle.same
#print axioms Trials.Triangle.exact_A
#print axioms Trials.Triangle.obstruct_B
#print axioms Trials.Planes.same
#print axioms Trials.Planes.exact_recovery
#print axioms Trials.Planes.near
#print axioms Trials.Planes.obstruct
#print axioms Trials.Antipodes.same
#print axioms Trials.Antipodes.no_merge
#print axioms Trials.Antipodes.near
#print axioms Trials.Antipodes.forced_merge
#print axioms Trials.Two.same
#print axioms Trials.Two.no_merge
#print axioms Trials.Two.forced_merge
#print axioms comparison
#print axioms Sparse.sufficient_recovery
#print axioms Rank.invertible
#print axioms Rank.inv_estimate
#print axioms Rank.mass_cap
#print axioms Rank.full_rank
#print axioms Rank.fixed_rate
#print axioms Rank.vanishing
#print axioms Sparse.sufficient_live_merge
#print axioms Samples.certified_gap
#print axioms Samples.sample_recovery
#print axioms Samples.occupancy_exact
#print axioms Samples.hall_probability
#print axioms Rare.original
#print axioms Rare.support_count
#print axioms Rare.coherence
#print axioms Rare.marginal_min
#print axioms Rare.cooccurrence
#print axioms Rare.population
#print axioms Rare.failure_mass
#print axioms Rare.exponential
#print axioms Tilt.physical
#print axioms Tilt.low_cost
#print axioms Tilt.tail_integral
#print axioms Tilt.cmp_cost
#print axioms Tilt.lower
#print axioms Tilt.upper
#print axioms Tilt.obstruction
end Dictionary
