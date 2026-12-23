module

public import StructureCompetition.BinaryForms.GridWitness
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! Rotated angular means of absolute projection powers reproduce the homogeneous radial power. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

open MeasureTheory

def meanWeight (d : ℕ) := ∫ s : ℝ in (0)..(2*π), |cos s|^d

theorem meanWeight_bounds (d : ℕ) : 0≤meanWeight d ∧ meanWeight d≤2*π := by
  unfold meanWeight
  refine ⟨intervalIntegral.integral_nonneg (by positivity) (fun x _ => by positivity),?_⟩
  have hh : (∫ s : ℝ in (0)..(2*π), |cos s|^d) ≤ ∫ _ : ℝ in (0)..(2*π), (1:ℝ) := by
    refine intervalIntegral.integral_mono_on (by positivity)
      ((continuous_cos.abs.pow d).intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _) ?_
    intro x _
    exact pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one _)
  simpa [intervalIntegral.integral_const] using hh

theorem proj_continuous (d : ℕ) (a : ℝ) (z : ℂ) :
    Continuous (fun s => |coordAt (s+a) z|^d) := by
  simp only [coordAt_formula]
  fun_prop

theorem proj_polar (z : ℂ) (s a : ℝ) : coordAt (s+a) z=‖z‖*cos (s+(a-z.arg)) := by
  have hh : ‖z‖ • cis z.arg=z := by
    rw [Complex.real_smul]
    exact Complex.norm_mul_exp_arg_mul_I _
  conv_lhs => rhs;rw [←hh]
  rw [coordAt_scale,coordAt_cis,show z.arg-(s+a)=-(s+(a-z.arg)) by ring,Real.cos_neg]

theorem translated_weight (d : ℕ) (v : ℝ) :
    (∫ s : ℝ in (0)..(2*π), |cos (s+v)|^d)=meanWeight d := by
  have hp : Function.Periodic (fun s => |cos s|^d) (2*π) := by
    intro x
    simp only [Real.cos_add_two_pi]
  rw [intervalIntegral.integral_comp_add_right (fun x => |cos x|^d) v,zero_add,add_comm _ v]
  simpa [meanWeight] using Function.Periodic.intervalIntegral_add_eq hp v 0

theorem projection_mean (d : ℕ) (a : ℝ) (z : ℂ) :
    (∫ s : ℝ in (0)..(2*π), |coordAt (s+a) z|^d)=meanWeight d*planePower d z := by
  simp only [proj_polar,abs_mul,abs_of_nonneg (norm_nonneg z),mul_pow]
  rw [intervalIntegral.integral_const_mul,translated_weight,mul_comm,planePower]

end
end StructureCompetition.BinaryForms
