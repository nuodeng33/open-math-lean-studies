module

public import RankCompetition.NR01.ShadowLimit108

/-!
# Thirteen terms are necessary from order 108
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Odd

open Cubic

variable {n : ℕ}

open Slice

variable {r d : ℕ} {W : Submodule ℝ (Fin r → ℝ)} {b : Fin r → ℝ}

theorem lower_108 (h : Factors (slack 108) r) : 13 ≤ r := by
  by_contra! hlt
  obtain ⟨p⟩ := Pair.of_factors (by decide) (h.pad (s := 12) (by omega))
  exact impossible_108 p

theorem lower_from_108 (hn : 108 ≤ n) (h : Factors (slack n) r) : 13 ≤ r := by
  rcases hn.eq_or_lt with rfl|ht
  · exact lower_108 h
  exact lower_from_109 ht h

theorem bounds_108 : Exact 108 13 ∨ Exact 108 14 := by
  have hupper : Factors (slack 108) 14 := by
    have h := upper 108 (by decide)
    rwa [show prediction 108 = 14 by decide] at h
  by_cases h : Factors (slack 108) 13
  · exact Or.inl ⟨h, fun _ hr => lower_108 hr⟩
  refine Or.inr ⟨hupper,?_⟩
  intro r hr
  change Factors (slack 108) r at hr
  by_contra! ht
  exact h (hr.pad (by omega))

end RankCompetition.NR01.Odd
