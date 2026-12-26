module

public import RankCompetition.NR01.ShadowCapTwelve

/-!
# Thirteen terms are necessary from order 110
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


theorem lower_from_110 (hn : 110 ≤ n) (h : Factors (slack n) r) : 13 ≤ r := by
  by_contra! hlt
  let : NeZero n := ⟨by omega⟩
  have h3 : 3 ≤ n := by omega
  obtain ⟨p⟩ := Pair.of_factors h3 (h.pad (s := 12) (by omega))
  obtain ⟨hs,hl,hr⟩ := twelve_dimensions p (by omega)
  obtain ⟨e,_⟩ := p.big_reps h3
  have hv : n ≤ Fintype.card (Points p.bigDir p.base) := by
    simpa using Fintype.card_le_of_embedding e
  have hleft := twelve_snap (p.big_no_ray h3) p.base_pos rfl (by omega) (hn.trans hv)
  have hright := twelve_snap (p.flip.no_ray h3) p.flip.base_pos
    (show finrank ℝ p.flip.dir = 12+1-finrank ℝ p.bigDir by omega) (by omega)
    (hn.trans (p.flip.count_le h3))
  have he := hleft.combined hright (by omega) (by omega) (by omega) (by omega) (by omega)
    le_rfl (fun _ hz => ⟨p.flip.subset_enlarged hz.1,hz.2⟩)
    (fun i => ⟨(p.big_normalized h3 _).mpr
      ⟨p.subset_enlarged (p.H_mem i),p.mass_H h3 i⟩,p.h_nn i⟩) (p.flip.H_feasible h3)
  have hu : n ≤ 2 * ((finrank ℝ p.bigDir + (12+1-finrank ℝ p.bigDir)) * (112-n)) := by
    rw [add_mul]
    exact he
  rw [show finrank ℝ p.bigDir + (12+1-finrank ℝ p.bigDir) = 13 by omega] at hu
  omega

theorem lower_110 (h : Factors (slack 110) r) : 13 ≤ r := lower_from_110 le_rfl h

theorem bounds_110 : Exact 110 13 ∨ Exact 110 14 := by
  have hupper : Factors (slack 110) 14 := by
    have h := upper 110 (by decide)
    rwa [show prediction 110 = 14 by decide] at h
  by_cases h : Factors (slack 110) 13
  · exact Or.inl ⟨h, fun _ hr => lower_110 hr⟩
  refine Or.inr ⟨hupper,?_⟩
  intro r hr
  change Factors (slack 110) r at hr
  by_contra! ht
  exact h (hr.pad (by omega))

end RankCompetition.NR01.Odd
