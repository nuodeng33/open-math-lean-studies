module

public import RankCompetition.NR01.ShadowFull

/-!
# The even order at the twelve-label vertex bound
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

theorem twelve_small_simple {W : Submodule ℝ (Fin 12 → ℝ)} {b : Fin 12 → ℝ}
    (hw : NoRay W) (hb : ∀ i, 0 < b i) (hd : finrank ℝ W = 6)
    (hv : 112 ≤ Fintype.card (Points W b)) :
    (∀ x : Points W b, BasisSet W (active x.val)) ∧ Fintype.card (Points W b) = 112 := by
  obtain ⟨c,hc,hpos,hp⟩ := exists_generic W b hb
  obtain ⟨e,he⟩ := hp.embedding hc hpos
  have hl := Fintype.card_le_of_embedding e
  obtain ⟨hmax,hpairs⟩ := hc.six_near hw (Fintype.card_fin 12) hd (by omega)
  have hs := hp.simple_if hc e he fun S h =>
    faces_cover (k := 2) (by rw [Fintype.card_fin]; decide)
      (by rw [Fintype.card_fin,hpairs];decide) (by omega)
  exact ⟨hs,by omega⟩

theorem twelve_impossible (p : Pair 112 12) : False := by
  obtain ⟨q,hq,hbig⟩ := p.sides (by decide)
  obtain ⟨hsmall,hsmall'⟩ := twelve_small_simple (q.flip.no_ray (by decide)) q.flip.base_pos hq
    (q.flip.count_le (by decide))
  obtain ⟨e,_⟩ := q.big_reps (by decide)
  have hle : 112 ≤ Fintype.card (Points q.bigDir q.base) := by
    simpa using Fintype.card_le_of_embedding e
  obtain ⟨hcount,hshape⟩ := twelve_seven (q.big_no_ray (by decide)) q.base_pos
    (Fintype.card_fin 12) hbig (by omega)
  have ha : Regular q.H 7 := regular_of_full q (by decide) le_rfl
    (fun i => ⟨(q.big_normalized (by decide) _).mpr
      ⟨q.subset_enlarged (q.H_mem i),q.mass_H (by decide) i⟩,q.h_nn i⟩)
    hbig hshape.simple hcount
  have hb : Regular q.U 6 := regular_of_full (W := q.flip.dir) q.flip (by decide)
    (fun _ hz => ⟨q.flip.subset_enlarged hz.1,hz.2⟩)
    (q.flip.H_feasible (by decide)) hq hsmall hsmall'
  have := full_dimension q (by decide) (by decide) (by decide) (by decide) (by decide) ha hb
  omega

end RankCompetition.NR01.Odd.Cubic

namespace RankCompetition.NR01.Odd

theorem lower_112 {r : ℕ} (h : Factors (slack 112) r) : 13 ≤ r := by
  by_contra! hr
  obtain ⟨p⟩ := Pair.of_factors (by decide : 3 ≤ 112) (h.pad (s := 12) (by omega))
  exact Cubic.twelve_impossible p

theorem lower_from_111 {n r : ℕ} (hn : 111 ≤ n) (h : Factors (slack n) r) : 13 ≤ r := by
  rcases show n = 111 ∨ n = 112 ∨ 113 ≤ n by omega with rfl|rfl|hs
  · exact lower_111 h
  · exact lower_112 h
  exact lower_thirteen hs h

theorem bounds_112 : Exact 112 13 ∨ Exact 112 14 := by
  have hu : Factors (slack 112) 14 := by
    have := upper 112 (by decide)
    rwa [show prediction 112 = 14 by decide] at this
  by_cases he : Factors (slack 112) 13
  · exact Or.inl ⟨he,fun _ h => lower_112 h⟩
  refine Or.inr ⟨hu,?_⟩
  intro r hr
  change Factors (slack 112) r at hr
  by_contra! h
  exact he (hr.pad (by omega))

end RankCompetition.NR01.Odd
