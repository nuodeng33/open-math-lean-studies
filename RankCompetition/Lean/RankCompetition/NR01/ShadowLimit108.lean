module

public import RankCompetition.NR01.ShadowFourCapacity

/-!
# Comparing the two estimates at order 108
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Odd.Cubic

open Gon

variable {n : ℕ}

open Slice

variable {r d : ℕ} {W : Submodule ℝ (Fin r → ℝ)} {b : Fin r → ℝ}

theorem numeric_108 {k l : ℕ} (h : d = 6 ∨ d = 7)
    (hx : k ≤ 1) (hy : l ≤ 1) (hz : k = 0 → l = 0 → 108 ≤ 2*(d*4+(13-d)*4))
    (ha : 108 ≤ cost d (13-d) k l) (hb : 108 ≤ cost (13-d) d l k) : False := by
  rcases h with rfl|rfl <;> interval_cases k <;> interval_cases l <;>
    norm_num [cost] at ha <;> norm_num [cost] at hb <;> norm_num at hz

theorem no_108 (p : Pair 108 12) {d : ℕ} (hd : d = 6 ∨ d = 7)
    (hp : Capacity p.bigDir p.base d 108)
    (hp' : Capacity p.flip.dir p.flip.base (13-d) 108) : False := by
  obtain ⟨e,he⟩ := (side_big p).selected (by decide)
  obtain ⟨f,hf⟩ := (side_small p.flip).selected (by decide)
  have hp₂ : Capacity p.bigDir p.base (12+1-(13-d)) 108 := by
    rw [show 12+1-(13-d) = d by omega]
    exact hp
  obtain ⟨hx,hy,hz,ha⟩ := combined_cost (agree_big p) (agree_small p.flip)
    (side_big p) (side_small p.flip) (by decide) (by decide)
    (by omega) (by omega) (by omega) (by omega) hp hp' he hf
  obtain ⟨_,_,_,hb⟩ := combined_cost (agree_small p.flip) (agree_big p)
    (side_small p.flip) (side_big p) (by decide) (by decide)
    (by omega) (by omega) (by omega) (by omega) hp' hp₂ hf he
  rw [show 12+1-(13-d) = d by omega] at hb
  exact numeric_108 hd hx hy hz ha hb

theorem impossible_108 (p : Pair 108 12) : False := by
  obtain ⟨hs,hl,hr⟩ := twelve_dimensions p (by decide)
  obtain ⟨e,_⟩ := p.big_reps (by decide)
  have hv : 108 ≤ Fintype.card (Points p.bigDir p.base) := by
    simpa using Fintype.card_le_of_embedding e
  have hleft := capacity_108 (p.big_no_ray (by decide)) p.base_pos rfl (by omega) hv
  have hright := capacity_108 (p.flip.no_ray (by decide)) p.flip.base_pos
    (show finrank ℝ p.flip.dir = 13-finrank ℝ p.bigDir by omega) (by omega)
    (p.flip.count_le (by decide))
  exact no_108 p (by omega) hleft hright

end RankCompetition.NR01.Odd.Cubic
