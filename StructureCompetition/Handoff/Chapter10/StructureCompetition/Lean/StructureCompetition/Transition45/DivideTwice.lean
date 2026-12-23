module

public import StructureCompetition.Transition45.Vertical

/-! An analytic function stationary along the central section has a jointly analytic quadratic factor. -/

@[expose] public section

namespace StructureCompetition.Transition45
open Filter Topology Set
noncomputable section

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {p : P} {t : ℝ} {z : P × ℝ} {f g : P × ℝ → ℝ}

theorem factor_derivative (hf : AnalyticAt ℝ f (p,t)) (hg : AnalyticAt ℝ g (p,t))
    (he : ∀ᶠ z in 𝓝 (p,t), f z-f (z.1,0) = z.2 * g z) :
    vertical f (p,t) = g (p,t) + t * vertical g (p,t) := by
  have h₁ := (vertical_deriv hf).sub_const (f (p,0))
  have h₂ := (hasDerivAt_id' t).fun_mul (vertical_deriv hg)
  have ht : Tendsto (fun a => (p,a)) (𝓝 t) (𝓝 (p,t)) := tendsto_const_nhds.prodMk_nhds tendsto_id
  rw [h₁.unique (h₂.congr_of_eventuallyEq (ht.eventually he)),one_mul]

theorem quotient_rule (hf : AnalyticAt ℝ f (p,0)) (hg : AnalyticAt ℝ g (p,0))
    (he : ∀ᶠ z in 𝓝 (p,(0:ℝ)), f z-f (z.1,0) = z.2 * g z) :
    (∀ᶠ q in 𝓝 p, vertical f (q,0) = g (q,0)) ∧
    vertical (vertical f) (p,0) = 2 * vertical g (p,0) := by
  have d : ∀ᶠ z in 𝓝 (p,(0:ℝ)), vertical f z = g z + z.2 * vertical g z := by
    filter_upwards [hf.eventually_analyticAt,hg.eventually_analyticAt,
      eventually_eventually_nhds.mpr he] with z h k e using factor_derivative h k e
  constructor
  · have ht : Tendsto (fun q => (q,(0:ℝ))) (𝓝 p) (𝓝 (p,0)) :=
      tendsto_id.prodMk_nhds tendsto_const_nhds
    exact (ht.eventually d).mono fun _ h => by simpa using h
  have ht : Tendsto (fun a => (p,a)) (𝓝 (0:ℝ)) (𝓝 (p,0)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have h₁ := vertical_deriv (vertical_analytic hf)
  have h₂ := (vertical_deriv hg).add ((hasDerivAt_id' _).fun_mul (vertical_deriv (vertical_analytic hg)))
  rw [h₁.unique (h₂.congr_of_eventuallyEq (ht.eventually d))]
  ring

theorem analytic_square (h : AnalyticAt ℝ f (p,0))
    (he : ∀ᶠ q in 𝓝 p, vertical f (q,0) = 0) :
    ∃ g : P × ℝ → ℝ, AnalyticAt ℝ g (p,0) ∧ vertical (vertical f) (p,0) = 2 * g (p,0) ∧
      ∀ᶠ z in 𝓝 (p,(0:ℝ)), f z-f (z.1,0) = z.2^2 * g z := by
  obtain ⟨u,hu,h₁⟩ := analytic_division h
  obtain ⟨g,hg,h₂⟩ := analytic_division hu
  obtain ⟨first,last⟩ := quotient_rule h hu h₁
  rw [((quotient_rule hu hg h₂).1).self_of_nhds] at last
  refine ⟨g,hg,last,?_⟩
  have ht : Tendsto Prod.fst (𝓝 (p,(0:ℝ))) (𝓝 p) := continuousAt_fst
  filter_upwards [h₁,h₂,ht.eventually first,ht.eventually he] with z a b c d
  rw [← c,d,sub_zero] at b
  rw [a,b,pow_two,mul_assoc]

end
end StructureCompetition.Transition45
