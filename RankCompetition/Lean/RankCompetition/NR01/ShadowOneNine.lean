module

public import RankCompetition.NR01.ShadowTwelveMargin

/-!
# Thirteen terms are necessary from order 109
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


theorem lower_from_109 (hn : 109 ≤ n) (h : Factors (slack n) r) : 13 ≤ r := by
  by_contra! hlt
  let : NeZero n := ⟨by omega⟩
  have h3 : 3 ≤ n := by omega
  obtain ⟨p⟩ := Pair.of_factors h3 (h.pad (s := 12) (by omega))
  obtain ⟨hs,hl,hr⟩ := twelve_dimensions p (by omega)
  obtain ⟨e,_⟩ := p.big_reps h3
  have hv : n ≤ Fintype.card (Points p.bigDir p.base) := by
    simpa using Fintype.card_le_of_embedding e
  have hleft := twelve_margin (p.big_no_ray h3) p.base_pos rfl (by omega) (hn.trans hv)
  have hright := twelve_margin (p.flip.no_ray h3) p.flip.base_pos
    (show finrank ℝ p.flip.dir = 12+1-finrank ℝ p.bigDir by omega) (by omega)
    (hn.trans (p.flip.count_le h3))
  exact margin_bound p (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) hleft hright

theorem lower_109 (h : Factors (slack 109) r) : 13 ≤ r := lower_from_109 le_rfl h

theorem bounds_109 : Exact 109 13 ∨ Exact 109 14 := by
  have hupper : Factors (slack 109) 14 := by
    have h := upper 109 (by decide)
    rwa [show prediction 109 = 14 by decide] at h
  by_cases h : Factors (slack 109) 13
  · exact Or.inl ⟨h, fun _ hr => lower_109 hr⟩
  refine Or.inr ⟨hupper,?_⟩
  intro r hr
  change Factors (slack 109) r at hr
  by_contra! ht
  exact h (hr.pad (by omega))

end RankCompetition.NR01.Odd
