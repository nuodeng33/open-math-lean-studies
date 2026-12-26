module

public import CostTransport.Discrepancy

@[expose] public section
namespace MultiplicationBudget.CostTransport
open ReverseBounds StableProfiles CostFlatness Finset MeasureTheory Filter
noncomputable section

open scoped Classical

variable {P : Sample} {K : ℝ} {A : Set ℝ}

theorem interval (h : Test P A K) {J : Set ℝ} (hJ : J.OrdConnected) :
    |((P.s.filter fun i => P.c i/K ∈ J).card:ℝ)/P.N -
      volume.real (J ∩ Set.Icc (0:ℝ) 2)/2| ≤
      226*(sigma P A K)^(1/4:ℝ) := by
  let u := Real.sqrt (sigma P A K)
  let v := Real.sqrt u
  have pu : 0 < u := h.flat.positive
  have pv : 0 < v := Real.sqrt_pos_of_pos pu
  have eq : v = (sigma P A K)^(1/4:ℝ) := by
    unfold v u
    rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,←Real.rpow_mul h.pos.le]
    norm_num
  have bound : (∫ p, gap p ∂plan P K)/(56*v) ≤ 57*v := by
    rw [div_le_iff₀ (by positivity)]
    have h₁ : (∫ p, gap p ∂plan P K) ≤ 3187*u := price h.n_pos h.flat
    have h₂ : v^2 = u := Real.sq_sqrt pu.le
    linarith only [h₁,h₂,pu]
  rw [←empirical_mass P K hJ.measurableSet,←length hJ.measurableSet,←eq]
  exact (interval_bound (couple h.n_pos K) hJ
    (by positivity : 0 < 56*v)).trans (by linarith only [bound])

/-- COST-STABILITY theorem and (1), with one coupling for all
intervals. No continuity of the empirical distribution is needed. -/
theorem cost_stability (h : Test P A K) :
    IsProbabilityMeasure (empirical P K) ∧ IsProbabilityMeasure uniform ∧
    (∃ π : Measure (ℝ × ℝ), Coupling (empirical P K) uniform π ∧
      (∫ p, |p.2-p.1| ∂π) ≤ 3187*Real.sqrt (sigma P A K)) ∧
    wassersteinOne (empirical P K) uniform ≤ 3187*Real.sqrt (sigma P A K) ∧
    ∀ J : Set ℝ, J.OrdConnected →
      |((P.s.filter fun i => P.c i/K ∈ J).card:ℝ)/P.N -
        volume.real (J ∩ Set.Icc (0:ℝ) 2)/2| ≤ 226*(sigma P A K)^(1/4:ℝ) :=
  ⟨empirical_probability P K h.n_pos,uniform_probability,
    ⟨plan P K,couple h.n_pos K,price h.n_pos h.flat⟩,
    wasserstein h.n_pos h.flat,fun _ => interval h⟩

end
end MultiplicationBudget.CostTransport
