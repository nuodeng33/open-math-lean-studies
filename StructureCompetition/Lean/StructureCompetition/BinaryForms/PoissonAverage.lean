module

public import StructureCompetition.BinaryForms.PoissonReadings

/-! First sum over finitely many samples, then average a pointwise packing inequality against the nonnegative harmonic correction. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

open Metric InnerProductSpace

variable {d D : ℕ} {H : ℂ[X]} {B : ℂ → ℂ} {r ρ : ℝ}
variable {ι : Type*} {T : Finset ι} {L s k : ι → ℝ}

theorem on_circle {z : ℂ} (hz : z∈sphere (0:ℂ) ρ) : radiusPoint (cis z.arg) ρ=z := by
  rw [mem_sphere,dist_zero_right] at hz
  rw [←hz,radiusPoint]
  exact Complex.norm_mul_exp_arg_mul_I _

theorem SlopeSamples.poisson_order (h : SlopeSamples D B T L s k)
    (hb : RatioBranch d H B) (hr : 0<r) (hρ : r<ρ) (hu : ρ<1)
    (z : ℂ) (hz : z∈sphere (0:ℂ) |ρ|) :
    meshSum D T.card (angleKernel ρ r)*potential B z≤
      ∑ i∈T, pairReading B (radiusPoint (cis (s i)) r) z := by
  rw [abs_of_pos (hr.trans hρ)] at hz
  have he := on_circle hz
  rw [mem_sphere,dist_zero_right] at hz
  have hn := hb.nonnegative (mem_disk.mpr (hz.trans_lt hu))
    (norm_pos_iff.mp (hz.symm ▸ (hr.trans hρ)))
  have hm := h.toPackedIntervals.mesh z.arg (Finset.Subset.refl _) h.inside _
    (fun x _ => kernel_nonneg hr hρ x) (kernel_mono hr hρ)
  apply le_trans (mul_le_mul_of_nonneg_right hm hn)
  rw [Finset.sum_mul]
  exact le_of_eq (Finset.sum_congr rfl (fun i _ => by
    have hh := pair_reading_value B hr hρ z.arg (s i)
    rw [he] at hh
    exact hh.symm))

theorem SlopeSamples.poisson_average (h : SlopeSamples D B T L s k)
    (hb : RatioBranch d H B) (hr : 0<r) (hρ : r<ρ) (hu : ρ<1) :
    meshSum D T.card (angleKernel ρ r)*potential B 0 ≤
      ∑ i∈T, potential B (radiusPoint (cis (s i)) r) := by
  have hp := hr.trans hρ
  have hm : CircleIntegrable (potential B) 0 ρ :=
    ContinuousOn.circleIntegrable' (by
      rw [abs_of_pos hp]
      exact (hb.harmonic hu).continuousOn.mono sphere_subset_closedBall)
  have hw (i : ι) := (radius_norm _ (circle_norm (s i)) hr).trans_lt hρ
  have hf (i) (_ : i∈T) := hb.pair_integrable (hw i) hu
  have hs := Real.circleAverage_mono
    (hm.const_smul (a := meshSum D T.card (angleKernel ρ r)))
    (CircleIntegrable.fun_sum T hf) (h.poisson_order hb hr hρ hu)
  rw [Real.circleAverage_smul,hb.average hp hu,smul_eq_mul,Real.circleAverage_fun_sum hf] at hs
  exact hs.trans_eq (Finset.sum_congr rfl (fun i _ => hb.pair_mean (hw i) hu))

end
end StructureCompetition.BinaryForms
