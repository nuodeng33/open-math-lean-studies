module

public import RankCompetition.NR01.FluxDeriv
public import RankCompetition.NR01.FluxPositive
public import RankCompetition.NR01.FluxSigns
public import RankCompetition.NR01.FluxSchur

/-!
Local inequality used in the upper half-plane. It holds for a relaxed
envelope with gradient anywhere in the closed unit disk.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RankCompetition.NR01.Flux

theorem pointwise (u v r₁ r₂ α β : ℝ)
    (hp : u^2 + v^2 + v ≤ 2)
    (hder : (α-a0 u v)^2+(β-b0 u v)^2 ≤ (radius u v)^2)
    (hq : (u-r₁)^2+(v-r₂)^2 ≤ 1) :
    0 ≤ 18 * (r₁^2+r₂^2+1-((u-r₁)^2+(v-r₂)^2)) - u^2 +
      ef u v r₁ r₂ α β + jg u v r₁ r₂ α β :=
  of_minors _ _ _ _ _ _ hder hq (lambda_nonneg _ _ hp) (h_pos _ _ hp)
    (det_pos _ _ hp) (schur_nonneg _ _ hp)

end RankCompetition.NR01.Flux
