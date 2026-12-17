module

public import O5CompactSlopeUniform
public import O5ResonantSphereGradient
public import O5QuadraticAnalyticClosureGate

@[expose] public section

/-! The square closure and original resonant eigensphere share one
ordinary finite-dimensional local analytic inequality. Its precise
statement is an implication input, not a declaration of new axioms. -/
open Filter Set InnerProductSpace
open scoped Topology
open MAIS.Decay MAIS.SelectionFaceProjection MAIS.SelectionTaylorRemainder MAIS.SelectionAngularVelocity
open MAIS.O5ExponentialAngular MAIS.O5Regular MAIS.O5ResonantTaylor MAIS.O5SlopeUniform

namespace MAIS.O5AnalyticSlope
noncomputable section

def AnalyticLocalSlope (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] : Prop :=
  ∀ (F : E → ℝ) (x : E), AnalyticAt ℝ F x →
    ∃ (R : ℝ), 0 < R ∧ ∃ (α : ℝ), 0 ≤ α ∧ α < 1 ∧ ∃ (C : ℝ), 0 < C ∧
      ∀ y : E, dist y x ≤ R → |F y-F x|^α ≤ C*‖gradient F y‖

def SmallFiniteDimensionalAnalyticSlope : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [FiniteDimensional ℝ E], AnalyticLocalSlope E

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem uniform_normalized_quartic_slope
    (hKL : SmallFiniteDimensionalAnalyticSlope) (ℓ : F → ℝ)
    (B : E →L[ℝ] E →L[ℝ] F) (Q : Submodule ℝ E) (l : ℝ) :
    ∃ ε α C : ℝ, 0 < ε ∧ 1/2 ≤ α ∧ α < 1 ∧ 0 < C ∧
      ∀ y : E, y ∈ Q → ‖y‖ = 1 → |quarticPullback ℓ B y-l| ≤ ε →
        |quarticPullback ℓ B y-l|^α ≤
          C*‖(tangentSpace Q y).starProjection (gradient (quarticPullback ℓ B) y)‖ := by
  let P := quarticPullback ℓ B
  let f : Q → ℝ := fun y => P (y:E)
  let g : Q → ℝ := fun y => P ((unit y : Q) : E)
  let q : Q → ℝ := fun y => ‖gradient g y‖
  let S : Set Q := Metric.sphere 0 1
  have hf : Continuous f := continuous_iff_continuousAt.mpr (fun x =>
    ((analyticAt_quarticPullback ℓ B (x:E)).comp
      (Q.subtypeₗᵢ.toContinuousLinearMap.analyticAt x)).continuousAt)
  have hUnit (x : Q) (hx : x ∈ S) : ‖x‖ = 1 := by
    simpa only [S,Metric.mem_sphere,dist_zero_right] using hx
  have hAgree (x : Q) (hx : x ∈ S) : g x = f x := by
    simp only [g,f,unit,hUnit x hx,inv_one,one_smul]
  have hLocal : ∀ x ∈ S, f x = l → ∃ U : Set Q, IsOpen U ∧ x ∈ U ∧
      ∃ a c : ℝ, 0 ≤ a ∧ a < 1 ∧ 0 < c ∧
        ∀ y ∈ U, y ∈ S → |f y-l|^a ≤ c*q y := by
    intro x hx hxV
    have hx0 : x ≠ 0 := by intro hz; simpa [hz] using hUnit x hx
    obtain ⟨r,hr,α,hα,hα',C,hC,hSlope⟩ :=
      hKL Q g x (analyticAt_normalizedQuarticOnPlane ℓ B Q hx0)
    refine ⟨Metric.ball x r,Metric.isOpen_ball,Metric.mem_ball_self hr,α,C,hα,hα',hC,?_⟩
    intro y hy hyS
    rw [← hxV,← hAgree x hx,← hAgree y hyS]
    exact hSlope y (Metric.mem_ball.mp hy).le
  obtain ⟨ε,α,C,hε,hα,hα',hC,h⟩ := uniform_slope_near_compact_level
    S (isCompact_sphere 0 1) f q hf (fun _ => norm_nonneg _) l hLocal
  refine ⟨ε,α,C,hε,hα,hα',hC,?_⟩
  intro v hv hv₁ hV
  let y : Q := ⟨v,hv⟩
  have hy : ‖y‖ = 1 := hv₁
  have hyS : y ∈ S := by simpa only [S,Metric.mem_sphere,dist_zero_right] using hy
  have hGradient := gradient_normalized_plane_eq_projected P Q (y:=y) hy
    (analyticAt_quarticPullback ℓ B v).differentiableAt
  have hm := congrArg (fun z : E => ‖z‖) hGradient
  change q y = ‖(tangentSpace Q v).starProjection (gradient P v)‖ at hm
  exact (h y hyS hV).trans_eq (by rw [hm])

#print axioms uniform_normalized_quartic_slope
end
end MAIS.O5AnalyticSlope
