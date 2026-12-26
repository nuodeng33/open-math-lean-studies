module

public import RankCompetition.NR01.ShadowMarginBound

/-!
# Twelve terms are necessary for all orders from 74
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


theorem min_eleven [NeZero n] (p : Pair n 11) (hn : 57 ≤ n) : 6 ≤ finrank ℝ p.dir := by
  obtain ⟨c,hc,hpos,hp⟩ := exists_generic p.dir p.base p.base_pos
  obtain ⟨e,_⟩ := hp.embedding hc hpos
  have hv := (p.count_le (by omega)).trans (Fintype.card_le_of_embedding e)
  by_contra! h
  have := hc.small_bound (p.no_ray (by omega)) (Fintype.card_fin _) (by omega)
  omega

theorem lower_from_74 (hn : 74 ≤ n) (h : Factors (slack n) r) : 12 ≤ r := by
  by_contra! hlt
  let : NeZero n := ⟨by omega⟩
  have h3 : 3 ≤ n := by omega
  obtain ⟨p⟩ := Pair.of_factors h3 (h.pad (s := 11) (by omega))
  have hdim : finrank ℝ p.bigDir = 6 ∧ finrank ℝ p.flip.dir = 6 := by
    have := p.enlarged_dim h3
    have := p.flip.mass_dim h3
    have := p.big_dim h3
    have := p.mass_dim h3
    have := min_eleven p (by omega)
    have := min_eleven p.flip (by omega)
    have := Submodule.finrank_mono p.subset_enlarged
    omega
  obtain ⟨e,_⟩ := p.big_reps h3
  have hv : n ≤ Fintype.card (Points p.bigDir p.base) := by
    simpa using Fintype.card_le_of_embedding e
  have hl := eleven_margin (p.big_no_ray h3) p.base_pos hdim.1 (hn.trans hv)
  have hr := eleven_margin (p.flip.no_ray h3) p.flip.base_pos hdim.2 (hn.trans (p.flip.count_le h3))
  exact margin_bound p hn (by omega) (by omega) (by omega)
    (by decide) (by decide) (by decide) (by decide) hl hr

theorem lower_74 (h : Factors (slack 74) r) : 12 ≤ r := lower_from_74 le_rfl h

theorem bounds_74 : Exact 74 12 ∨ Exact 74 13 := by
  have hupper : Factors (slack 74) 13 := by
    have h := upper 74 (by decide)
    rwa [show prediction 74 = 13 by decide] at h
  by_cases h : Factors (slack 74) 12
  · exact Or.inl ⟨h, fun _ hr => lower_74 hr⟩
  refine Or.inr ⟨hupper,?_⟩
  intro r hr
  change Factors (slack 74) r at hr
  by_contra! ht
  exact h (hr.pad (by omega))

end RankCompetition.NR01.Odd
