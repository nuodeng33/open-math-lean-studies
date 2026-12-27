module

public import NonrationalStatementCore
public import Fourteen.LimitPattern
import Mathlib.Tactic.Ring

/-!
# Rational approximation of the fourteen-point model

The integer tables are obtained from the parameter t = (4+5u)/(8+8u).
After clearing positive denominators, every prescribed positive entry is at
least one. Only row 16, column 13 changes between the rational approximants and
the exact model. The general certificate and convergence proof are shared by
both sizes.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open Filter Topology

namespace Fourteen
namespace LimitFamily




set_option maxHeartbeats 5000000 in
theorem verified : data.Verified := by decide

abbrev point := data.point
abbrev normal := data.normal
abbrev slack := data.slack

lemma regular {u : ℝ} (hu : 0 ≤ u) (f : Fin 20) (i : Fin 14)
    (hfi : ¬ (f = 16 ∧ i = 13)) :
    if Fourteen.onFace f i then slack u f i = 0 else 1 ≤ slack u f i :=
  Table.regular verified hu f i hfi

lemma exceptional (u : ℝ) :
    slack u 16 13 = 2 * (4 + 5 * u) * (4 + u) * (1 + u) ^ 2 * (16 + 16 * u - u ^ 2) := by
  have h := Table.exceptional verified u
  change slack u 16 13 = quart u (32,112,138,68,10) * _ at h
  rw [h]
  congr 1
  norm_num [quart]
  ring

theorem interval {u : ℝ} (hu : 0 ≤ u) (hu' : u < endpoint) :
    fixedEntries (point u) (normal u) ∧ 0 < slack u 16 13 :=
  Table.interval verified hu hu'

theorem limit_pattern : Fourteen.Pattern (point endpoint) (asForm ∘ normal endpoint) :=
  Table.limit_pattern verified

lemma rational (u : ℚ) :
    RatVec (point u) ∧
    ∀ f k, ∃ r : ℚ, (r : ℝ) = normal u f k :=
  data.rational u

end LimitFamily

open LimitFamily

/-- Both rational factors converge, with exactly one prescribed zero approached
through positive values. The other positive entries remain at least one. -/
theorem approximants :
    ∃ (p : ℕ → Fin 14 → Vec) (v : ℕ → Fin 20 → Vec)
      (p₀ : Fin 14 → Vec) (v₀ : Fin 20 → Vec),
      (∀ n, RatVec (p n) ∧
        (∀ f k, ∃ r : ℚ, (r : ℝ) = v n f k) ∧
        LimitFamily.fixedEntries (p n) (v n) ∧ 0 < asForm (v n 16) (p n 13)) ∧
      Tendsto p atTop (𝓝 p₀) ∧ Tendsto v atTop (𝓝 v₀) ∧
      Tendsto (fun n ↦ asForm (v n 16) (p n 13)) atTop (𝓝 0) ∧
      Fourteen.Pattern p₀ (asForm ∘ v₀) :=
  LimitFamily.data.approximants LimitFamily.verified

end Fourteen
