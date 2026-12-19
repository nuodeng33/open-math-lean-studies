module

public import NoiseMoments

@[expose] public section

noncomputable section
open Set Filter MeasureTheory Topology ProbabilityTheory
open scoped NNReal RealInnerProductSpace
namespace Dictionary

variable {n m : ℕ} {v : ℝ≥0} {lam : ℝ} {μ : Measure (Ambient n)}

theorem perturbation {U : Dict (Ambient n) m} {x : Ambient n} {z : Code m}
    (hl : 0 < lam) (hz : Minimizes lam x U z) (e : Ambient n) :
    loss lam x U + ⟪x - fit U z, e⟫ ≤ loss lam (x + e) U ∧
    loss lam (x + e) U ≤ loss lam x U + ⟪x - fit U z, e⟫ + ‖e‖ ^ 2 / 2 := by
  constructor
  · refine Eq.trans_le ?_ (dual_le_loss (y := x + e) hl (kkt hl hz).1)
    rw [← dual_eq hl hz, dual, dual, inner_add_right]
    ring
  refine (loss_le hl hz.1).trans_eq ?_
  rw [← hz.2, cost, cost, add_sub_right_comm x e, norm_add_sq_real]
  ring

theorem comparison_slice {U : Dict (Ambient n) m} {x : Ambient n} (hl : 0 < lam)
    (hi : Integrable (fun z => loss lam (x + WithLp.toLp 2 z) U) (iid n v)) :
    loss lam x U ≤ ∫ z, loss lam (x + WithLp.toLp 2 z) U ∂iid n v ∧
    (∫ z, loss lam (x + WithLp.toLp 2 z) U ∂iid n v) ≤ loss lam x U + n * (v:ℝ) / 2 := by
  obtain ⟨w, hw⟩ := min_exists hl x U
  have h₁ := gaussian_linear (x - fit U w) v
  have h₂ := gaussian_moment n v
  have h₃ := (integrable_const (μ := iid n v) (loss lam x U)).add h₁.1
  have h₄ : (∫ z, loss lam x U + ⟪x - fit U w, WithLp.toLp 2 z⟫ ∂iid n v) = loss lam x U := by
    rw [integral_add (integrable_const _) h₁.1, h₁.2]
    simp
  refine ⟨h₄.symm.trans_le (integral_mono h₃ hi (fun z => (perturbation hl hw _).1)),
    (integral_mono hi (h₃.add (h₂.1.div_const 2)) (fun z => (perturbation hl hw _).2)).trans_eq ?_⟩
  refine (integral_add h₃ (h₂.1.div_const 2)).trans ?_
  simp only [Pi.add_apply]
  rw [h₄, integral_div, h₂.2]

/-- Original expected cost: no choice of a measurable minimizing code is needed. -/
theorem comparison [IsProbabilityMeasure μ] (hm : Moment μ) (hl : 0 < lam)
    (U : Dict (Ambient n) m) (v : ℝ≥0) :
    objective lam μ U ≤ objective lam (noisy μ v) U ∧
    objective lam (noisy μ v) U ≤ objective lam μ U + n * (v:ℝ) / 2 := by
  have h := (combine_continuous n).measurable.aemeasurable (μ := μ.prod (iid n v))
  have hi := (integrable_map_measure (loss_datum U hl).aestronglyMeasurable h).mp
    (integrable_loss hl (noisy_moment hm v) U)
  have h₀ := integrable_loss hl hm U
  have he : objective lam (noisy μ v) U =
      ∫ x, ∫ z, loss lam (x + WithLp.toLp 2 z) U ∂iid n v ∂μ := by
    exact (integral_map h (loss_datum U hl).aestronglyMeasurable).trans (integral_prod _ hi)
  rw [he]
  refine ⟨integral_mono_ae h₀ hi.integral_prod_left ?_, ?_⟩
  · exact hi.prod_right_ae.mono fun _ hx => (comparison_slice hl hx).1
  refine (integral_mono_ae hi.integral_prod_left
    (h₀.add (integrable_const (μ := μ) (n * (v : ℝ) / 2))) ?_).trans_eq ?_
  · exact hi.prod_right_ae.mono fun _ hx => (comparison_slice hl hx).2
  simp only [Pi.add_apply]
  rw [integral_add h₀ (integrable_const _)]
  simp [objective]

#print axioms comparison
#print axioms gaussian_corollary
end Dictionary
