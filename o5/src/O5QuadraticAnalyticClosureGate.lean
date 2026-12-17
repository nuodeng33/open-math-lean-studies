module

public import O5QuadraticLocalSlopeBridge
public import O5QuadraticAnalyticEnergy

@[expose] public section

/-! Final deterministic reduction for the original square model: the
only external mathematical premise of the conditional full-λ law is
the ordinary finite-dimensional local analytic gradient inequality.
That analytic inequality is not asserted in this file. -/
open Filter Set MeasureTheory InnerProductSpace
open scoped Topology NNReal
open MAIS.Decay MAIS.SelectionRadial MAIS.SelectionEnergy MAIS.SelectionFaceOperator
open MAIS.O5ExponentialAngular

namespace MAIS.O5Regular
noncomputable section
variable {I G : Type} [Group G] [Fintype G] [Fintype I]
  [DecidableEq G] [DecidableEq I]

theorem packed_quadratic_gradient (rate : ℝ) (x : ParameterSpace I G) :
    gradient (fun z => quadraticObjective rate (parameterEquiv z)) x =
      -parameterUnpack (qVelocity rate (parameterEquiv x)) := by
  let j := (parameterEquiv : ParameterSpace I G ≃L[ℝ] Params I G).toContinuousLinearMap
  let d := InnerProductSpace.toDual ℝ (ParameterSpace I G)
  let F := fun z => quadraticObjective rate (j z)
  let g := gradient F x
  let p := j x
  let w := j (-g)
  let D := fderiv ℝ (quadraticObjective rate) p
  have hD : HasFDerivAt (quadraticObjective rate) D p :=
    (differentiable_quadraticObjective rate p).hasFDerivAt
  have h₁ : HasFDerivAt F (D.comp j) x := by
    change HasFDerivAt (quadraticObjective rate ∘ j) (D.comp j) x
    exact hD.comp x j.hasFDerivAt
  have h₂ : HasFDerivAt F (d g) x :=
    hasGradientAt_iff_hasFDerivAt.mp (h₁.differentiableAt.hasGradientAt)
  have hDeq : D.comp j = d g := h₁.unique h₂
  have hEq : -euclideanCovector w = D := by
    apply ContinuousLinearMap.ext
    intro y
    let z := parameterUnpack y
    have hz : j z = y := ContinuousLinearEquiv.apply_symm_apply parameterEquiv y
    have H := congrArg (fun L : ParameterSpace I G →L[ℝ] ℝ => L z) hDeq
    change D (j z) = inner ℝ g z at H
    rw [←hz,ContinuousLinearMap.neg_apply]
    change -euclideanCovector (parameterTables (-g)) (parameterTables z) = D (parameterTables z)
    rw [parameterTables_metric,inner_neg_left,neg_neg]
    exact H.symm
  have hReach : D ∈ quadraticReachable rate p :=
    ⟨fun _ => p,fun _ => D,tendsto_const_nhds,tendsto_const_nhds,fun _ => hD⟩
  have hCl : D ∈ quadraticClarke rate p := subset_closure (subset_convexHull ℝ _ hReach)
  have hw : w = qVelocity rate p := qVelocity_of_clarke (hEq.symm ▸ hCl)
  have hInv : parameterUnpack w = -g := ContinuousLinearEquiv.symm_apply_apply parameterEquiv (-g)
  rw [hw] at hInv
  change g = -parameterUnpack (qVelocity rate p)
  rw [hInv,neg_neg]

/-- Only an explicit mathematical hypothesis: no assertion of this
generic analytic theorem is smuggled into the original-model proof. -/
def PackedAnalyticLocalSlope (I G : Type) [Fintype I] [Fintype G] : Prop :=
  ∀ (F : ParameterSpace I G → ℝ) x, AnalyticAt ℝ F x →
    ∃ (R : ℝ), 0 < R ∧ ∃ (α : ℝ), 0 ≤ α ∧ α < 1 ∧ ∃ (C : ℝ), 0 < C ∧ ∀ y,
      dist y x ≤ R → |F y-F x|^α ≤ C*‖gradient F y‖

theorem quadraticLocalSlope_of_analytic_slope
    (hAnalytic : PackedAnalyticLocalSlope I G) (rate : ℝ) :
    QuadraticPhysicalLocalSlope (I := I) (G := G) rate := by
  intro q _
  let F : ParameterSpace I G → ℝ := fun t => quadraticObjective rate (parameterEquiv t)
  let x := parameterUnpack q
  have hf : AnalyticAt ℝ F x :=
    (analyticAt_quadraticObjective rate (parameterEquiv x)).comp
      ((parameterEquiv : ParameterSpace I G ≃L[ℝ] Params I G).toContinuousLinearMap.analyticAt x)
  obtain ⟨R,hR,α,hα,hα',C,hC,h⟩ := hAnalytic F x hf
  refine ⟨R,hR,α,hα,hα',C,hC,?_⟩
  intro y hy
  have h₀ := h (parameterUnpack y) hy
  change |F (parameterUnpack y)-F x|^α ≤ C*‖gradient F (parameterUnpack y)‖ at h₀
  rw [show F = (fun z => quadraticObjective rate (parameterEquiv z)) from rfl,
    packed_quadratic_gradient,norm_neg] at h₀
  have hinv (p : Params I G) : parameterEquiv (parameterUnpack p) = p :=
    ContinuousLinearEquiv.apply_symm_apply parameterEquiv p
  dsimp only [x] at h₀
  rw [hinv,hinv] at h₀
  rw [← packed_sq_norm,Real.sqrt_sq (norm_nonneg _)]
  exact h₀

theorem quadratic_integral_parameter_limit_of_analytic_slope
    (hAnalytic : PackedAnalyticLocalSlope I G) {rate : ℝ} (hRate : 0 < rate)
    {p v : ℝ → Params I G} (h : QuadraticIntegralPath rate p v) :
    ∃ q : Params I G, Tendsto p atTop (𝓝 q) :=
  quadratic_parameter_limit_of_physical_local_slope hRate
    (quadraticLocalSlope_of_analytic_slope hAnalytic rate) (quadratic_path_of_integral_path h)

theorem quadratic_integral_real_time_selection_of_analytic_slope
    [Nontrivial G] [Nonempty I]
    (hAnalytic : PackedAnalyticLocalSlope I G)
    {rate : ℝ} (hRate : 0 < rate) {τ : ℝ≥0} (hτ : 0 < τ)
    (p v : MAIS.SelectionAllOff.Seed I G → ℝ → Params I G)
    (hp : ∀ x, p x 0 = MAIS.SelectionAllOff.init x)
    (hflow : ∀ x, QuadraticIntegralPath rate (p x) (v x))
    (hmeas : ∀ t, Measurable (fun x => p x t)) :
    ∃ (B : MAIS.SelectionAllOff.Seed I G → Key G → ℝ) (E : Set ℝ), E.Countable ∧
      (∀ x k, Tendsto (fun t => quadraticWeight (p x t) k) atTop (𝓝 (B x k))) ∧
      ∀ ε ∉ E, IsProbabilityMeasure (MAIS.SelectionLaw.law (MAIS.SelectionAllOff.law τ) ε B) ∧
        (∀ S, Tendsto (fun t : ℝ =>
          MAIS.SelectionLaw.law (MAIS.SelectionAllOff.law τ) ε (fun x => quadraticWeight (p x t)) S)
          atTop (𝓝 (MAIS.SelectionLaw.law (MAIS.SelectionAllOff.law τ) ε B S))) ∧
        (0 < ε → ε < quadraticCutoff G →
          ∀ S : Set (Key G), 0 < MAIS.SelectionLaw.law (MAIS.SelectionAllOff.law τ) ε B {S}) :=
  quadratic_integral_real_time_selection_of_parameter_limit hRate hτ p v hp hflow hmeas
    (fun x => quadratic_integral_parameter_limit_of_analytic_slope hAnalytic hRate (hflow x))

#print axioms packed_quadratic_gradient
#print axioms quadratic_integral_real_time_selection_of_analytic_slope
end
end MAIS.O5Regular
