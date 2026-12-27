module

public import NonrationalStatementCore
public import Fourteen.LimitPattern
public import Fourteen.ThirteenBasic
import Mathlib.Tactic.Ring

/-!
# Rational approximation of the thirteen-point model

The integer tables are obtained from the parameter t = (4+5u)/(8+8u).
After clearing positive denominators, every prescribed positive entry is at
least one. Only row 3, column 12 changes between the rational approximants and
the exact model. The general certificate and convergence proof are shared by
both sizes.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open Filter Topology
open Fourteen

namespace Thirteen
namespace LimitFamily
open Fourteen.LimitFamily




set_option maxHeartbeats 5000000 in
theorem verified : data.Verified := by decide

abbrev point := data.point
abbrev normal := data.normal
abbrev slack := data.slack

lemma regular {u : ℝ} (hu : 0 ≤ u) (f : Fin 21) (i : Fin 13)
    (hfi : ¬ (f = 3 ∧ i = 12)) :
    if Thirteen.onFace f i then slack u f i = 0 else 1 ≤ slack u f i :=
  Table.regular verified hu f i hfi

lemma exceptional (u : ℝ) :
    slack u 3 12 = (1 + u) ^ 4 * (16 + 16 * u - u ^ 2) := by
  have h := Table.exceptional verified u
  change slack u 3 12 = quart u (1,4,6,4,1) * _ at h
  rw [h]
  congr 1
  norm_num [quart]
  ring

theorem interval {u : ℝ} (hu : 0 ≤ u) (hu' : u < endpoint) :
    fixedEntries (point u) (normal u) ∧ 0 < slack u 3 12 :=
  Table.interval verified hu hu'

theorem limit_pattern : Thirteen.Pattern (point endpoint) (asForm ∘ normal endpoint) :=
  Table.limit_pattern verified

lemma rational (u : ℚ) :
    (∀ i k, ∃ r : ℚ, (r : ℝ) = point u i k) ∧
    ∀ f k, ∃ r : ℚ, (r : ℝ) = normal u f k :=
  data.rational u

end LimitFamily

open Fourteen.LimitFamily (asForm)

/-- Both rational factors converge, with exactly one prescribed zero approached
through positive values. The other positive entries remain at least one. -/
theorem approximants :
    ∃ (p : ℕ → Fin 13 → Vec) (v : ℕ → Fin 21 → Vec)
      (p₀ : Fin 13 → Vec) (v₀ : Fin 21 → Vec),
      (∀ n, (∀ i k, ∃ r : ℚ, (r : ℝ) = p n i k) ∧
        (∀ f k, ∃ r : ℚ, (r : ℝ) = v n f k) ∧
        LimitFamily.fixedEntries (p n) (v n) ∧ 0 < asForm (v n 3) (p n 12)) ∧
      Tendsto p atTop (𝓝 p₀) ∧ Tendsto v atTop (𝓝 v₀) ∧
      Tendsto (fun n ↦ asForm (v n 3) (p n 12)) atTop (𝓝 0) ∧
      Thirteen.Pattern p₀ (asForm ∘ v₀) :=
  LimitFamily.data.approximants LimitFamily.verified

end Thirteen
