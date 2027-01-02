module

public import LogRank.KelvinMotion
public import Mathlib.Analysis.Calculus.Deriv.Slope

/-! At a weighted maximum only the right growth of the discount exponent is relevant. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Kelvin

open Finset Real
open scoped Classical
open Matrix Jet Compression Moment Square Square.Fast Square.Fast.Brook

variable {I J : Type} [Fintype I] [Fintype J] {d k m n : ℕ}
    {M : Matrix I (I × I) ℝ} {β : I → ℕ} {F G : FieldOf I}
    {r T s t c ε : ℝ}

open Set Filter
open scoped Topology
variable {φ H : ℝ → ℝ}

def discount (φ : ℝ → ℝ) (u : ℝ) := exp (-2*φ u)

def UpperSlope (T : ℝ) (φ : ℝ → ℝ) : Prop :=
  ∀ t u, 0 ≤ t → t ≤ u → u ≤ T → φ u - φ t ≤ 2*(u-t)

private theorem at_right_max {f : ℝ → ℝ} {y : ℝ} (ht : t < T)
    (hd : HasDerivAt f y t) (hm : ∀ u, t ≤ u → u ≤ T → f u ≤ f t) : y ≤ 0 := by
  refine le_of_tendsto hd.tendsto_slope_zero_right ?_
  have h : ∀ᶠ a : ℝ in 𝓝[>] 0, a < T-t :=
    (eventually_lt_nhds (sub_pos.mpr ht)).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,h] with a ha ha'
  change 0 < a at ha
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr ha.le)
    (sub_nonpos.mpr (hm _ (le_add_of_nonneg_right ha.le) (by linarith only [ha'])))

theorem peak_deriv {y : ℝ} (ht : 0 ≤ t) (hlt : t < T)
    (hd : HasDerivAt H y t) (hh : 0 ≤ H t) (hφ : UpperSlope T φ)
    (hm : ∀ u ∈ Icc 0 T, discount φ u * H u ≤ discount φ t * H t) : y ≤ 4 * H t := by
  let f (u) := H u - exp (4*(u-t)) * H t
  have hf : HasDerivAt f (y-4*H t) t := by
    apply (hd.fun_sub (((((hasDerivAt_id' t).sub_const t).const_mul 4).exp).mul_const
      (H t))).congr_deriv
    simp
  apply sub_nonpos.mp
  refine at_right_max hlt hf ?_
  intro u hu hu'
  simp only [f,sub_self,mul_zero,exp_zero,one_mul,sub_nonpos]
  apply le_of_mul_le_mul_left _ (exp_pos (-2*φ u))
  rw [← mul_assoc,← exp_add]
  exact (hm u ⟨ht.trans hu,hu'⟩).trans (mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr (by linarith only [hφ t u ht hu hu'])) hh)

theorem select_peak (hT : 0 ≤ T) (hφ : ContinuousOn φ (Icc 0 T))
    (hd : ∀ t ∈ Icc 0 T, DifferentiableAt ℝ H t) :
    ∃ t ∈ Icc 0 T, ∀ u ∈ Icc 0 T, discount φ u * H u ≤ discount φ t * H t := by
  have h : ContinuousOn H (Icc 0 T) :=
    fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have hw : ContinuousOn (discount φ) (Icc 0 T) := by
    exact Real.continuous_exp.comp_continuousOn
      ((continuousOn_const (c := (-2:ℝ))).mul hφ)
  obtain ⟨u,hu,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hT) (hw.mul h)
  exact ⟨u,hu,fun _ hx => hm hx⟩

end LogRank.Kelvin
