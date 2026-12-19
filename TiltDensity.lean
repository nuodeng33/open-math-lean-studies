module

public import TrialPlane
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Topology ProbabilityTheory
open scoped NNReal RealInnerProductSpace
namespace Dictionary

variable {n m : ℕ} {v : ℝ≥0} {lam : ℝ} {μ : Measure (Ambient n)}


namespace Tilt
open Trials Metric
abbrev E := Ambient 2
abbrev N := RawNoise 2
abbrev Ξ (z : N) : E := WithLp.toLp ((2 : ℕ) : ENNReal) z

def pdf (v : ℝ≥0) (r : ℝ) : ℝ := (2*Real.pi*v)⁻¹ * Real.exp (-r^2/(2*v))

theorem prod_pdf (z : N) (v : ℝ≥0) :
    gaussianPDFReal 0 v (z 0) * gaussianPDFReal 0 v (z 1) = pdf v ‖Ξ z‖ := by
  have hn : ‖Ξ z‖^2 = z 0 * z 0 + z 1 * z 1 := by
    rw [← real_inner_self_eq_norm_sq,Algebraic.euclidean_product,Fin.sum_univ_two]
  simp only [pdf,gaussianPDFReal,sub_zero,hn]
  rw [mul_mul_mul_comm,← Real.exp_add,← sq,inv_pow]
  rw [Real.sq_sqrt (by positivity)]
  congr 2
  ring

theorem density (hv : v ≠ 0) (f : E → ℝ) :
    (∫ z, f (Ξ z) ∂iid 2 v) = ∫ y : E, pdf v ‖y‖ * f y := by
  let e := MeasurableEquiv.piFinTwo (fun _ => ℝ)
  have h := measurePreserving_piFinTwo (fun _ : Fin 2 => gaussianReal 0 v)
  have hv' := volume_preserving_piFinTwo (fun _ => ℝ)
  let F := fun t : ℝ × ℝ => f (Ξ (e.symm t))
  have hi : (∫ z, f (Ξ z) ∂iid 2 v) = ∫ t, F t ∂(gaussianReal 0 v).prod (gaussianReal 0 v) := by
    rw [← h.integral_comp e.measurableEmbedding F]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    change f (Ξ z) = f (Ξ (e.symm (e z)))
    rw [e.symm_apply_apply]
  rw [hi,gaussianReal_of_var_ne_zero _ hv,prod_withDensity (measurable_gaussianPDF _ _)
    (measurable_gaussianPDF _ _),integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (ae_of_all _ fun t => ENNReal.mul_lt_top gaussianPDF_lt_top gaussianPDF_lt_top)]
  change (∫ t : ℝ × ℝ, (gaussianPDF 0 v t.1 * gaussianPDF 0 v t.2).toReal • F t) = _
  rw [← hv'.integral_comp e.measurableEmbedding]
  have hp := PiLp.volume_preserving_toLp (Fin 2)
  rw [← hp.integral_comp (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).measurableEmbedding]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  change (gaussianPDF 0 v (z 0) * gaussianPDF 0 v (z 1)).toReal • f (Ξ (e.symm (e z))) =
    pdf v ‖Ξ z‖ * f (Ξ z)
  rw [e.symm_apply_apply,ENNReal.toReal_mul,toReal_gaussianPDF,toReal_gaussianPDF,
    prod_pdf,smul_eq_mul]

#print axioms density
end Tilt
end Dictionary
