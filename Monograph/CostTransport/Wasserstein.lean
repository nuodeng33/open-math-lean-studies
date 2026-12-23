module

public import CostTransport.Coupling

@[expose] public section
namespace MultiplicationBudget.CostTransport
open ReverseBounds StableProfiles CostFlatness Finset MeasureTheory Filter
noncomputable section

/-- Real-line couplings with finite first transport cost. -/
structure Coupling (μ ν : Measure ℝ) (π : Measure (ℝ × ℝ)) : Prop where
  probability : IsProbabilityMeasure π
  source : π.map Prod.fst = μ
  target : π.map Prod.snd = ν
  finite : Integrable gap π

def costs (μ ν : Measure ℝ) :=
  {x : ℝ | ∃ π : Measure (ℝ × ℝ), Coupling μ ν π ∧ (∫ p, gap p ∂π) = x}

def wassersteinOne (μ ν : Measure ℝ) := sInf (costs μ ν)

variable {μ ν : Measure ℝ} {π : Measure (ℝ × ℝ)} {P : Sample} {K u : ℝ}
  {e : ℝ → ℝ}

lemma Coupling.upper (h : Coupling μ ν π) :
    0 ≤ wassersteinOne μ ν ∧ wassersteinOne μ ν ≤ ∫ p, gap p ∂π := by
  have nonneg (x) (hx : x ∈ costs μ ν) : 0 ≤ x := by
    obtain ⟨_,_,rfl⟩ := hx
    exact integral_nonneg fun _ => abs_nonneg _
  have member : (∫ p, gap p ∂π) ∈ costs μ ν := ⟨π,h,rfl⟩
  exact ⟨le_csInf ⟨_,member⟩ nonneg,csInf_le ⟨0,fun _ hx => nonneg _ hx⟩ member⟩

theorem couple (hn : 0 < P.N) (K : ℝ) :
    Coupling (empirical P K) uniform (plan P K) :=
  ⟨plan_probability P K hn,first P K,second P K hn,plan_integrable P K⟩

theorem price (hn : 0 < P.N) (h : Flat P K u e) :
    (∫ p, gap p ∂plan P K) ≤ 3187*u := by
  rw [plan_cost,one_div_mul_eq_div,div_le_iff₀ hn]
  exact total_bill h

theorem wasserstein (hn : 0 < P.N) (h : Flat P K u e) :
    wassersteinOne (empirical P K) uniform ≤ 3187*u :=
  (couple hn K).upper.2.trans (price hn h)

end
end MultiplicationBudget.CostTransport
