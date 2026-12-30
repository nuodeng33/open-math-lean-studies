module

public import LogRank.BrookDial
public import Mathlib.Analysis.Calculus.Deriv.Slope

/-! At the maximum of a weighted quantity the right derivative suffices, including at zero. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook

open Filter Set Real
open scoped Topology
variable {T t : ℝ}

def q (t : ℝ) := exp (-(399/200:ℝ)*t)

theorem q_pos (t : ℝ) : 0 < q t := exp_pos _

theorem q_zero : q 0 = 1 := by simp [q]

theorem hasDerivAt_q (t : ℝ) : HasDerivAt q (-(399/200:ℝ)*q t) t := by
  unfold q
  exact ((hasDerivAt_id' t).const_mul (-(399/200:ℝ))).exp.congr_deriv (by ring)

private theorem right_derivative {F : ℝ → ℝ} {u : ℝ} (ht : t ∈ Icc 0 T) (hlt : t < T)
    (hf : HasDerivAt F u t) (hm : ∀ x ∈ Icc 0 T, F x ≤ F t) : u ≤ 0 := by
  refine le_of_tendsto hf.tendsto_slope_zero_right ?_
  have h : ∀ᶠ a : ℝ in 𝓝[>] 0, a < T-t :=
    (eventually_lt_nhds (sub_pos.mpr hlt)).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,h] with a ha ha'
  change 0 < a at ha
  have hta : t+a ∈ Icc 0 T :=
    ⟨add_nonneg ht.1 ha.le,by linarith only [ha']⟩
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr ha.le) (sub_nonpos.mpr (hm _ hta))

theorem weighted_peak {F F' : ℝ → ℝ} (hT : 0 ≤ T)
    (hd : ∀ t ∈ Icc 0 T, HasDerivAt F (F' t) t) :
    ∃ t ∈ Icc 0 T, (∀ x ∈ Icc 0 T, q x * F x ≤ q t * F t) ∧
      (t = T ∨ F' t ≤ 399/200 * F t) := by
  have hc : ContinuousOn (fun u => q u * F u) (Icc 0 T) :=
    fun t ht => ((hasDerivAt_q t).fun_mul (hd t ht)).continuousAt.continuousWithinAt
  obtain ⟨t,ht,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hT) hc
  refine ⟨t,ht,fun _ hx => hm hx,?_⟩
  rcases ht.2.eq_or_lt with h|h
  · exact Or.inl h
  have hp := right_derivative ht h ((hasDerivAt_q t).fun_mul (hd t ht)) (fun _ hx => hm hx)
  right
  apply le_of_mul_le_mul_left _ (q_pos t)
  linarith only [hp]

end LogRank.Square.Fast.Brook
