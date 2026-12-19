module

public import TiltHalf
public import TiltLaw

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Topology ProbabilityTheory
open scoped NNReal RealInnerProductSpace
namespace Dictionary

variable {n m : ℕ} {v : ℝ≥0} {lam : ℝ} {μ : Measure (Ambient n)}


namespace Tilt
open Trials Metric

variable {W : Dict E 2}

theorem lower (hl : 0 < lam) (hv : 0 < (v:ℝ)) (h : Recovers truth W (1/200)) :
    Real.exp (-9/(128*v))/(294912*v) ≤ objective lam (noisy base v) W := by
  have hm : Measurable (Ξ : N → E) := by unfold Ξ; fun_prop
  have hi : Integrable (fun z => disk.indicator (fun _ => (1:ℝ)) (Ξ z)) (iid 2 v) :=
    ((integrable_const (μ := (iid 2 v).map Ξ) _).indicator
      (show MeasurableSet disk from measurableSet_ball)).comp_measurable hm
  have hs : (∫ z, disk.indicator (fun _ => (1:ℝ)) (Ξ z) ∂iid 2 v)/128 ≤ slice lam v W 0 := by
    rw [← integral_div]
    refine integral_mono (hi.div_const 128) (slice_int hl v 0 W) (fun z => ?_)
    by_cases hz : Ξ z ∈ disk
    · rw [indicator_of_mem hz]
      exact low_cost hl h hz
    rw [indicator_of_notMem hz,zero_div]
    exact loss_nonneg hl
  have ht : 0 ≤ slice lam v W 1 := integral_nonneg fun _ => loss_nonneg hl
  rw [average hl]
  rw [show Real.exp (-9/(128*v))/(294912*v) =
    Real.exp (-9/(128*v))/(1152*v)/128/2 by ring]
  linarith [disk_mass hv]

theorem upper (hl : 0 < lam) (hv : 0 < (v:ℝ)) (hv' : (v:ℝ) ≤ 1/400)
    (hc : lam ≤ Real.exp (-1/(8*v))) :
    objective lam (noisy base v) C < 19 * Real.exp (-1/(8*v)) := by
  rw [average hl]
  nlinarith [upper_slice hl hv 0, upper_slice hl hv 1,
    mul_le_mul_of_nonneg_right hv' (Real.exp_pos (-1/(8*v))).le]

theorem strict_gap (hv : 0 < (v:ℝ)) (hv' : (v:ℝ) ≤ 1/400) :
    19 * Real.exp (-1/(8*v)) < Real.exp (-9/(128*v))/(294912*v) := by
  have h : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have h₂ : (2:ℝ)^21 ≤ Real.exp 21 := by
    have ht := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) h 21
    rw [← Real.exp_nat_mul] at ht
    norm_num at ht ⊢
    exact ht
  have he : (21:ℝ) < 7/(128*v) := (lt_div_iff₀ (by positivity)).mpr (by linarith)
  have hc : 19 * (294912*(v:ℝ)) < Real.exp (7/(128*v)) :=
    lt_trans (by linarith) (Real.exp_lt_exp.mpr he)
  rw [lt_div_iff₀ (by positivity),
    show (-9:ℝ)/(128*v) = 7/(128*v) + -1/(8*v) by ring,Real.exp_add,mul_right_comm]
  exact mul_lt_mul_of_pos_right hc (Real.exp_pos _)

/-- Variance v = σ². The statement is on the actual independent Gaussian model. -/
theorem obstruction (hl : 0 < lam) (hv : 0 < (v:ℝ)) (hv' : (v:ℝ) ≤ 1/400)
    (hc : lam ≤ Real.exp (-1/(8*v)))
    (hu : Optimal lam (noisy (Sparse.law truth events (Measure.dirac 1)) v) W) :
    ¬ Recovers truth W (1/200) := by
  rw [physical] at hu
  intro h
  exact ((upper hl hv hv' hc).trans (strict_gap hv hv')).not_ge ((lower hl hv h).trans (hu C))

#print axioms lower
#print axioms upper
#print axioms obstruction
end Tilt
end Dictionary
