import KSFullCSIntegration

namespace KSChern
open KSFull KSClifford KSTorus Finset
open scoped Matrix Matrix.Norms.Operator ContDiff
noncomputable section

variable {N : Type*} [Fintype N] [DecidableEq N]

open KSEnergy

namespace ChartFamily
variable {S E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace E] [CompleteSpace W]
    (H : ChartFamily N S E W)

theorem full (δ : ℝ) (hδ : 0 < δ) :
    ∃ t : ℝ, 0 < alpha t ∧ 0 < epsilon t ∧ epsilon t < δ ∧
    ∀ (c : S) (s : ℚ), s ≠ 0 →
    ∀ witness : represents (curv (normalized (H.profile c))) (s:ℝ),
    (H.actual.gauge witness).startingData (epsilon t) c →
    (H.actual.gauge witness).Analysis c cp cq (axisNormal t) →
    ∀ d : ℚ, 0 < d → ∀ (x y : Fin 8 → ℝ)
      (hx : vDot ℝ d x x = 1) (hy : vDot ℝ d y y = 1) (h : vDot ℝ d x y = 0),
        H.actual.Output s d x y hx hy h :=
  H.actual.transferAll δ hδ

end ChartFamily

end
end KSChern
