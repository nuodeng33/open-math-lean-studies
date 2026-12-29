module

public import LogRank.PhaseGramClosed
public import LogRank.PhaseGramBernoulli
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-! The four-product formula converges inside the closed cone. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.PhaseGram

open Matrix Filter
open scoped Topology

theorem quadratic_exp_limit (z w : ℂ) :
    Tendsto (fun n : ℕ => (1 + ((n : ℂ)⁻¹ * z + ((n : ℂ)⁻¹)^2 * w)) ^ n)
      atTop (𝓝 (Complex.exp z)) := by
  apply Complex.tendsto_one_add_pow_exp_of_tendsto
  have hi : Tendsto (fun n : ℕ => (n : ℂ)⁻¹) atTop (𝓝 0) := by
    have hr : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto _).comp hr
  have hh : Tendsto (fun n : ℕ => z + (n : ℂ)⁻¹ * w) atTop (𝓝 z) := by
    simpa using (tendsto_const_nhds (x := z)).add (hi.mul_const w)
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have h : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp

variable {X Y : Type} [Fintype X] [Fintype Y]

theorem direction_sep (a : X → ℝ) (b : Y → ℝ) :
    Separable (Matrix.of fun (i j : X × Y) =>
      Complex.exp (direction (a i.1) (b i.2) (a j.1) (b j.2))) := by
  apply separable_of_tendsto
    (fun n => (stepMatrix_sep (Real.sqrt (n : ℝ)⁻¹) a b).entryPow n)
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  have hsq (n : ℕ) : (Real.sqrt (n : ℝ)⁻¹)^2 = (n : ℝ)⁻¹ :=
    Real.sq_sqrt (by positivity)
  simp only [Matrix.of_apply, stepMatrix, hsq, Complex.ofReal_inv, Complex.ofReal_natCast]
  exact quadratic_exp_limit _ _

theorem exp_sum_sep {I : Type} (s : Finset I) (a : X → I → ℝ) (b : Y → I → ℝ) :
    Separable (Matrix.of fun (i j : X × Y) =>
      Complex.exp (∑ k ∈ s, direction (a i.1 k) (b i.2 k) (a j.1 k) (b j.2 k))) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (ones_sep (X := X) (Y := Y))
  | @insert k s hk ih =>
      have hf := direction_sep (fun i => a i k) (fun j => b j k)
      convert hf.hadamard ih using 1
      ext i j
      simp [Finset.sum_insert hk, Complex.exp_add]

end LogRank.PhaseGram
