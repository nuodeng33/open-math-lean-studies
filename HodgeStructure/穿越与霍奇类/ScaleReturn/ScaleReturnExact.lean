import ScaleReturnBoundary

namespace ScaleReturn

open MeasureTheory Set
open scoped Classical

open Filter Topology

def Quantitative (cost : ℝ → ℝ) (can : ℕ → Prop) (C : ℕ → ℝ) (H : ℕ → ℕ) :=
  ∀ m : ℕ, ∀ η : ℝ, 0 < η → η ≤ 1/2 →
    ∀ R, C m * (η⁻¹ ^ H m) ≤ R → cost R < m + 1 - η → can m

theorem power_returns {cost : ℝ → ℝ} {can : ℕ → Prop}
    {C : ℕ → ℝ} {H : ℕ → ℕ} (hp : Quantitative cost can C H) : Returns cost can :=
  fun m η hη he => ⟨_,hp m η hη he⟩

theorem half_finite {cost : ℝ → ℝ} {can : ℕ → Prop}
    {C : ℕ → ℝ} {H : ℕ → ℕ} (hp : Quantitative cost can C H) {m : ℕ}
    (hn : ¬ can m) (hu : ∀ R, cost R ≤ m + 1) :
    Tendsto cost atTop (𝓝 ((m:ℝ) + 1)) :=
  finite_limit (power_returns hp) hn hu

theorem no_finite {cost : ℝ → ℝ} {can : ℕ → Prop}
    {C : ℕ → ℝ} {H : ℕ → ℕ} (hp : Quantitative cost can C H) (hn : ∀ m, ¬can m) :
    Tendsto cost atTop atTop :=
  missing_limit (power_returns hp) hn

end ScaleReturn
