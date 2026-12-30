module

public import LogRank.TraceCapProject

/-! Physical inversion at the smaller scale used by the final protocol. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Grade.BasinCap

open Finset Real
open scoped Classical
open Equiv Matrix Jet Compression Square
/-- The short inverse is supplied independently of the weight cap. -/
abbrev Inverse : Prop :=
  ∀ {Z : Type} [Fintype Z] {d k : ℕ} {f v : Key Z d → ℝ}
    {η ξ : ℝ} {P : Op Z d} {L : ℝ},
    (2:ℝ)^6400 ≤ L → (d:ℝ) ≤ L^2048 → 1 ≤ d → en f ≤ 1 → en v ≤ 1 →
    central v → f (empty Z d) = 0 → DegreeLE f k → k+k = d →
    0 < η → Moment.Contractive P →
    Cost (hankel v - P*hankel v) (η^2) →
    (∀ i, P (empty Z d) i = 0) →
    en (dilate ((d:ℝ)*L) f) ≤ 1 →
    (∀ s, 1 ≤ s → s ≤ d → ∀ H : Op Z d, Moment.Contractive H →
      L^(2*s) * en (read (P*H) (concat f f) s) ≤ η^2*(1+Angle.mass H)) →
    0 < ξ → (4^d*η)^255 ≤ ξ^128 →
    |f ⬝ᵥ v|^4 ≤ (2:ℝ)^(85*d)*ξ

end LogRank.Grade.BasinCap
