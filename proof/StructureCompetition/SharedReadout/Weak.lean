module

public import StructureCompetition.SharedReadout.Distribution
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Weak convergence of the empirical angular probability measures

SHARED-READOUT.md §2. The measures live on the real angle interval
inside ℝ. Endpoints may be identified for the projective interpretation.
The zero-size value is defined only to index the sequence by ℕ.
-/

@[expose] public section
namespace StructureCompetition.SharedReadout
open Real Set MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] (F : SharedFamily E)

theorem density_measurable : Measurable (density F) :=
  measurable_of_tendsto_metrizable (fun n => (envelope_continuous F n).measurable)
    (tendsto_pi_nhds.mpr (envelope_tendsto F))

theorem density_integrable : IntegrableOn (density F) (Ioc (0:ℝ) π) := by
  have h : IntegrableOn (fun _ => (1:ℝ)) (Ioc (0:ℝ) π) :=
    integrableOn_const measure_Ioc_lt_top.ne
  refine h.mono' (density_measurable F).aestronglyMeasurable (Eventually.of_forall ?_)
  intro x
  rw [Real.norm_eq_abs,abs_of_pos (density_pos F x)]
  exact density_le_one F x

def angularMeasure : Measure ℝ :=
  (volume.restrict (Ioc (0:ℝ) π)).withDensity (fun t => ENNReal.ofReal (density F t))

lemma angular_total : angularMeasure F univ = ENNReal.ofReal (mass (density F) π) := by
  have hn : (0 : ℝ → ℝ) ≤ᵐ[volume.restrict (Ioc (0:ℝ) π)] (density F) :=
    Eventually.of_forall fun t => (density_pos F t).le
  rw [angularMeasure,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (density_integrable F) hn,mass,
    intervalIntegral.integral_of_le pi_pos.le]

def angularProbability : ProbabilityMeasure ℝ :=
  ⟨(ENNReal.ofReal (mass (density F) π))⁻¹ • angularMeasure F,by
    rw [isProbabilityMeasure_iff,smul_apply,smul_eq_mul,angular_total]
    exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (density_mass_pos F)).ne'
      ENNReal.ofReal_ne_top⟩

theorem angular_integral (ψ : ℝ → ℝ) :
    ∫ t, ψ t ∂(angularProbability F : Measure ℝ) = angularAverage F ψ := by
  change (∫ t, ψ t ∂((ENNReal.ofReal (mass (density F) π))⁻¹ • angularMeasure F)) = _
  rw [integral_smul_measure,ENNReal.toReal_inv,ENNReal.toReal_ofReal (density_mass_pos F).le,
    smul_eq_mul,angularMeasure,integral_withDensity_eq_integral_toReal_smul
      (density_measurable F).ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) ψ,
    angularAverage,div_eq_inv_mul,mass,intervalIntegral.integral_of_le pi_pos.le]
  simp only [ENNReal.toReal_ofReal (density_pos F _).le,smul_eq_mul,mass,
    intervalIntegral.integral_of_le pi_pos.le]

def empiricalPositive {k : ℕ} (h : 0 < k) (c : Fin k → ℝ) : ProbabilityMeasure ℝ :=
    ⟨(k:ℝ≥0∞)⁻¹ • ∑ i, Measure.dirac (c i),by
      rw [isProbabilityMeasure_iff,smul_apply,sum_apply,smul_eq_mul]
      simp only [Measure.dirac_apply_of_mem (mem_univ _),Finset.sum_const,Finset.card_univ,
        Fintype.card_fin,nsmul_eq_mul,mul_one]
      exact ENNReal.inv_mul_cancel (by positivity) (ENNReal.natCast_ne_top _)⟩

def empiricalProbability {k : ℕ} (c : Fin k → ℝ) : ProbabilityMeasure ℝ :=
  if h : 0 < k then empiricalPositive h c else ⟨Measure.dirac 0,inferInstance⟩

theorem empirical_integral {k : ℕ} (hk : 0 < k) (c : Fin k → ℝ) (ψ : ℝ → ℝ) :
    ∫ t, ψ t ∂(empiricalProbability c : Measure ℝ) = empirical c ψ := by
  have hm : (empiricalProbability c : Measure ℝ) = (k:ℝ≥0∞)⁻¹ • ∑ i, Measure.dirac (c i) := by
    have eq : empiricalProbability c = empiricalPositive hk c := dite_eq_left hk
    rw [eq]
    rfl
  rw [hm,integral_smul_measure,ENNReal.toReal_inv,ENNReal.toReal_natCast,
    integral_finsetSum_measure (fun i _ => integrable_dirac (by finiteness)),
    smul_eq_mul,empirical,div_eq_inv_mul]
  simp only [integral_dirac]

theorem weak_from_scale {T : ∀ k : ℕ, Fin k → Space E} {c : ∀ k : ℕ, Fin k → ℝ}
    (hT : ∀ k i, T k i ∈ grass F.A)
    (hc : ∀ k i, closest F.frame (T k i) (c k i)) (ho : optimalScale F T) :
    Tendsto (fun k => empiricalProbability (c k)) atTop (𝓝 (angularProbability F)) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro ψ
  rw [angular_integral]
  have hb : ∃ B : ℝ, ∀ t, |ψ t| ≤ B :=
    ⟨‖ψ‖,fun t => by rw [← Real.norm_eq_abs]; exact ψ.norm_coe_le_norm t⟩
  refine (empirical_convergence_bounded F hT hc ho ψ.continuous hb).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  exact (empirical_integral hk (c k) ψ).symm

/-- Asymptotically optimal admissible lists, with arbitrary nearest
angles and repetitions counted, converge weakly to a(t)dt / ∫a. -/
theorem weak_distribution (hF : regularDensity F)
    {T : ∀ k : ℕ, Fin k → Space E} {c : ∀ k : ℕ, Fin k → ℝ}
    (hT : ∀ k i, T k i ∈ F.A)
    (hc : ∀ k i, closest F.frame (T k i) (c k i)) (ho : optimalRatio F T) :
    Tendsto (fun k => empiricalProbability (c k)) atTop (𝓝 (angularProbability F)) :=
  weak_from_scale F (fun k i => subset_grass _ (hT k i)) hc ((ratio_iff_scale F hF).mp ho)

end
end StructureCompetition.SharedReadout
