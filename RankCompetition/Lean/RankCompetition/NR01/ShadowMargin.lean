module

public import RankCompetition.NR01.ShadowElevenWeight

/-!
# Three vertices below a cap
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

variable {K : ℕ}

structure Margin (W : Submodule ℝ (Fin r → ℝ)) (b : Fin r → ℝ) (d K : ℕ) : Prop where
  dim : finrank ℝ W = d
  limited : (singular W b).card ≤ 1
  higher : K ≤ Fintype.card (Points W b) + 2 → Snap W b d K ∧ Escape W b d

theorem margin_of_generic (hb : ∀ i, 0 < b i) (hr : 3 ≤ r)
    (hd : finrank ℝ W = d) (hv : K ≤ Fintype.card (Points W b) + 3)
    (h : ∀ c, Generic W c → Fintype.card (Points W b) ≤ Fintype.card (Points W c) →
      Fintype.card (Points W c) ≤ K ∧ PairCover W c ∧
      (K ≤ Fintype.card (Points W c) → num W c 3 = r.choose 3))
    (he : ∀ c, Generic W c → Fintype.card (Points W b) ≤ Fintype.card (Points W c) →
      K ≤ Fintype.card (Points W b) + 2 → PairCover W c → Escape W c d) :
    Margin W b d K := by
  obtain ⟨c,hc,hpos,hp⟩ := exists_generic W b hb
  obtain ⟨e,_⟩ := hp.embedding hc hpos
  have hle := Fintype.card_le_of_embedding e
  obtain ⟨hmax,hpair,_⟩ := h c hc hle
  have hs := split_count hp hc hpos (k := 2) hpair
  refine ⟨hd,by omega,fun hhv => ⟨snap_of_generic hb hr hd hhv h,?_⟩⟩
  intro U T hu ht hcard
  obtain ⟨j,hj,y,hy⟩ := he c hc hle hhv hpair U T hu ht hcard
  obtain ⟨z,hz⟩ := hp.specialize hc y.property
  exact ⟨j,hj,z,hy.trans hz⟩

theorem eleven_margin {Q : Submodule ℝ (Fin 11 → ℝ)} {c : Fin 11 → ℝ}
    (hQ : NoRay Q) (hb : ∀ i, 0 < c i) (hd : finrank ℝ Q = 6)
    (hv : 74 ≤ Fintype.card (Points Q c)) : Margin Q c 6 77 := by
  apply margin_of_generic hb (by decide) hd (by omega)
  · exact fun _ h hle => eleven_cap h hQ hd (hv.trans hle)
  exact fun _ _ _ _ => escape_six (by decide)

end RankCompetition.NR01.Odd.Cubic
