module

public import StructureCompetition.PencilSelection.ScaledWeak

/-!
# Scaling into the monomial box uniformly on bounded targets

ONE-DIRECTION.md §1. All 43 free coordinates of the target acquire
at least two powers of the shrinking scale. The normalized analytic
parameters extend across scale zero.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

open scoped ContDiff

def scaledData (y : SeedVector) (s : ℝ) : SeedVector := fun i => y i*s^(44-i.val)

def tailScale (d : ℝ) := Real.sqrt (2*(-d))

def scaledSeed (y : SeedVector) (s : ℝ) := seedSolve (scaledData y s)

def tailSeed (Y : ℝ[X]) (d : ℝ) := scaledSeed (lowTarget Y) (tailScale d)⁻¹

variable {Y : ℝ[X]} {y : SeedVector} {s d M : ℝ}

theorem scaledData_coeff (h : centered44 Y) (s : ℝ) :
    lowTarget (Y.scaleRoots s) = scaledData (lowTarget Y) s := by
  funext i
  rw [lowTarget,scaledData,lowTarget,coeff_scaleRoots,h.2.1]

theorem scaledData_zero (y : SeedVector) : scaledData y 0 = 0 := by
  ext i
  rw [scaledData,zero_pow (by omega : 44-i.val ≠ 0),mul_zero]
  rfl

theorem scaledData_bound (hy : ‖y‖ ≤ M) (hs : |s| ≤ 1) :
    ‖scaledData y s‖ ≤ M * s^2 := by
  have hp := (norm_nonneg y).trans hy
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  rw [scaledData,Real.norm_eq_abs,abs_mul,abs_pow,← sq_abs s]
  exact mul_le_mul ((Real.norm_eq_abs _).symm.trans_le ((norm_le_pi_norm y i).trans hy))
    (pow_le_pow_of_le_one (abs_nonneg _) hs (by omega)) (by positivity) hp

theorem scaledData_smooth (y : SeedVector) : ContDiff ℝ ω (scaledData y) := by
  rw [contDiff_pi]
  intro i
  exact contDiff_const.mul (contDiff_id.pow _)

theorem scaledSeed_regular (h : ‖scaledData y s‖ ≤ targetRadius) :
    ContDiffAt ℝ ω (scaledSeed y) s :=
  (monomial_inverse h).2.2.2.comp s (scaledData_smooth y).contDiffAt

theorem scaledSeed_zero (y : SeedVector) : ContDiffAt ℝ ω (scaledSeed y) 0 :=
  scaledSeed_regular (by rw [scaledData_zero,norm_zero];exact targetRadius_pos.le)

theorem tailScale_pos (h : d < 0) : 0 < tailScale d :=
  Real.sqrt_pos_of_pos (mul_pos (by norm_num) (neg_pos.mpr h))

theorem tailScale_large : Tendsto tailScale atBot atTop :=
  Real.tendsto_sqrt_atTop.comp (Tendsto.const_mul_atTop (by norm_num : (0:ℝ) < 2)
    tendsto_neg_atBot_atTop)

theorem tailScale_analytic (h : d < 0) : ContDiffAt ℝ ω tailScale d :=
  (contDiffAt_const.mul contDiffAt_id.neg).sqrt (by dsimp;linarith)

theorem tail_small (M : ℝ) :
    ∀ᶠ d in atBot, d < 0 ∧
      ∀ y : SeedVector, ‖y‖ ≤ M → ‖scaledData y (tailScale d)⁻¹‖ ≤ targetRadius := by
  have h : Tendsto (fun d => (tailScale d)⁻¹) atBot (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tailScale_large
  have hs := h.abs
  have ht := (h.pow 2).const_mul M
  rw [abs_zero] at hs
  rw [zero_pow (by decide : 2 ≠ 0),mul_zero] at ht
  filter_upwards [eventually_lt_atBot 0,hs.eventually (gt_mem_nhds zero_lt_one),
    ht.eventually (gt_mem_nhds targetRadius_pos)] with d hd he hm
  exact ⟨hd,fun _ hy => (scaledData_bound hy he.le).trans hm.le⟩

end
end StructureCompetition.PencilSelection
