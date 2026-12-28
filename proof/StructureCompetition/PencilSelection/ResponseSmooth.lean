module

public import StructureCompetition.PencilSelection.RationalBasis

/-!
# Smooth dependence of the trial response on its two polynomial inputs

PAIR-OBSTRUCTION.md §5. The two elementary pivots are the only
denominators of this response. In particular the operator bound
does not require nonzero high-row tests on arbitrary nearby trials.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

variable {x : TrialSpace} {p : TrialSpace → ℝ[X]}

theorem TrialRows.coefficients (h : TrialRows x p) :
    ContDiffAt ℝ 1 (fun y => coefficients (p y)) x := by
  have he : ContDiffAt ℝ 1 (fun y => fun i : Fin 65 => (p y).coeff i.val) x :=
    contDiffAt_pi.mpr (fun i => (h i.val).smooth)
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 65 => ℝ)).symm
  exact e.contDiff.contDiffAt.comp x he

theorem Pivotal.smooth (h : Pivotal (upper x) (lower x)) :
    ContDiffAt ℝ 1 response x := by
  have hc : ContDiffAt ℝ 1 (fun y => fun i : Fin 65 =>
      coefficients (trialRetraction (upper y) (lower y) (X^i.val))) x :=
    contDiffAt_pi.mpr (fun i => (h.retraction_rule (X^i.val)).coefficients)
  exact h.product_rule.coefficients.prodMk hc

theorem Pivotal.nearby (h : Pivotal (upper x) (lower x)) :
    ∀ᶠ y in 𝓝 x, Pivotal (upper y) (lower y) := by
  have hf := (trial_upper x 24).smooth.continuousAt.tendsto.eventually_ne h.1
  have hg := ((trial_upper x).erase (trial_lower x) h.1 20).smooth.continuousAt.tendsto.eventually_ne h.2
  exact hf.and hg

theorem TrialRows.limit {a : ℕ → TrialSpace} (h : TrialRows x p)
    (ha : Tendsto a atTop (𝓝 x)) : CoeffLimit (fun n => p (a n)) (p x) :=
  fun i => (h i).smooth.continuousAt.tendsto.comp ha

end
end StructureCompetition.PencilSelection
