module

public import LogRank.TraceCapProject

/-! The matching order and the recovery exponent vary with the same integer. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Grade.RillCap

open Finset Real
open scoped Classical
open Equiv Matrix Jet Compression Square
/-- The short inverse is supplied independently of the weight cap. -/
abbrev Inverse (n : ℕ) : Prop :=
  ∀ {Z : Type} [Fintype Z] {d k : ℕ} {f v : Key Z d → ℝ}
    {η ξ : ℝ} {P : Op Z d} {L : ℝ},
    (2:ℝ)^6400 ≤ L → 2^400*((n:ℝ)+1)^6 ≤ L → (d:ℝ) ≤ L^(n+1) → 1 ≤ d → en f ≤ 1 → en v ≤ 1 →
    central v → f (empty Z d) = 0 → DegreeLE f k → k+k = d →
    0 < η → Moment.Contractive P →
    Cost (hankel v - P*hankel v) (η^2) →
    (∀ i, P (empty Z d) i = 0) →
    en (dilate ((d:ℝ)*L) f) ≤ 1 →
    (∀ s, 1 ≤ s → s ≤ d → ∀ H : Op Z d, Moment.Contractive H →
      L^(2*s) * en (read (P*H) (concat f f) s) ≤ η^2*(1+Angle.mass H)) →
    0 < ξ → (4^d*η)^(2*n-1) ≤ ξ^n →
    |f ⬝ᵥ v|^4 ≤ (2:ℝ)^(85*d)*ξ

end LogRank.Grade.RillCap
