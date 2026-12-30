module

public import LogRank.TraceCapProject

/-! The sole input from the continuous spectral inversion. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Grade.BrookCap

open Finset Real
open scoped Classical
open Equiv Matrix Jet Compression Square
/-- The short inverse is supplied independently of the weight cap. -/
abbrev Inverse (C : ℝ) : Prop :=
  ∀ {Z : Type} [Fintype Z] {d k : ℕ} {f v : Key Z d → ℝ}
    {η ξ : ℝ} {P : Op Z d} {L : ℝ},
    4 ≤ L → C * (d:ℝ)^3 ≤ L^32 → 1 ≤ d → en f ≤ 1 → en v ≤ 1 →
    central v → f (empty Z d) = 0 → DegreeLE f k → k+k = d →
    0 < η → Moment.Contractive P →
    Cost (hankel v - P*hankel v) (η^2) →
    (∀ i, P (empty Z d) i = 0) →
    en (dilate ((d:ℝ)*L) f) ≤ 1 →
    (∀ s, 1 ≤ s → s ≤ d → ∀ H : Op Z d, Moment.Contractive H →
      L^(2*s) * en (read (P*H) (concat f f) s) ≤ η^2*(1+Angle.mass H)) →
    0 < ξ → (4^d*η)^255 ≤ ξ^128 →
    |f ⬝ᵥ v|^4 ≤ C^d*ξ

end LogRank.Grade.BrookCap
