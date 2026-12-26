module

public import RankCompetition.NR01.ShadowHidden

/-!
# A lower bound with one unselected vertex on either side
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


variable (p : Pair 76 11)

theorem near_side : SimpleSide p p.dir 6 := by
  have h := p.near (by decide)
  exact ⟨fun _ hz => ⟨p.subset_enlarged hz.1,hz.2⟩,p.H_feasible (by decide),h.dim,h.simple⟩

theorem near_full (h : 77 ≤ Fintype.card (Points p.dir p.base)) : False := by
  have hq := p.near (by decide)
  have hr := p.flip.near (by decide)
  have hs := Slice.saturation (p.no_ray (by decide)) p.base_pos
    (Fintype.card_fin 11) hq.dim.le h
  have hle := hidden_lower p (by decide) (d := 6) (by decide) (by decide) (by decide)
    (near_side p) (near_side p.flip) hs.cover
  have := hr.upper
  have := hq.upper
  omega

theorem near_visible : Regular p.H 6 := by
  have hs := near_side p
  have h0 := p.count_le (by decide)
  have h1 : ¬77 ≤ Fintype.card (Points p.dir p.base) := near_full p
  exact regular_of_full p (by decide) hs.sub hs.feasible hs.dim hs.simple (by omega)

include p in
theorem eleven_impossible : False := by
  have h' := complementary_linear p (by decide) (d := 6) (by decide) (by decide)
    (near_visible p) (near_visible p.flip)
  omega

end RankCompetition.NR01.Odd.Cubic

namespace RankCompetition.NR01.Odd

theorem lower_76 {r : ℕ} (h : Factors (slack 76) r) : 12 ≤ r := by
  by_contra! hr
  obtain ⟨p⟩ := Pair.of_factors (by decide : 3 ≤ 76) (h.pad (s := 11) (by omega))
  exact Cubic.eleven_impossible p

theorem lower_from_75 {n r : ℕ} (hn : 75 ≤ n) (h : Factors (slack n) r) : 12 ≤ r := by
  rcases show n = 75 ∨ n = 76 ∨ n = 77 ∨ 78 ≤ n by omega with rfl|rfl|rfl|hs
  · exact lower_75 h
  · exact lower_76 h
  · exact lower_77 h
  exact lower_twelve hs h

theorem bounds_76 : Exact 76 12 ∨ Exact 76 13 := by
  have hu : Factors (slack 76) 13 := by
    have := upper 76 (by decide)
    rwa [show prediction 76 = 13 by decide] at this
  by_cases h : Factors (slack 76) 12
  · exact Or.inl ⟨h,fun _ hf => lower_76 hf⟩
  refine Or.inr ⟨hu,?_⟩
  intro r hr
  change Factors (slack 76) r at hr
  by_contra! ht
  exact h (hr.pad (by omega))

end RankCompetition.NR01.Odd
