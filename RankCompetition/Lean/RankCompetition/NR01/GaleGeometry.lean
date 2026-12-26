module

public import RankCompetition.NR01.GaleGeomRotate

/-!
# The finite evidence forced by a lift of dimension at most four
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Gale

open RankCompetition.NR01.Odd Odd.Gon Transfer

variable {n : ℕ} [NeZero n] {p : Pair n 9}

theorem Chart.report (C : Chart p) (hn : 25 ≤ n) (D : Fin n → Face)
    (h : ∀ i, C.Carries (D i) i) (u : Fin n) :
    Report C.plus C.slope (initial hn D u) := by
  refine ⟨fun _ => (h _).1,?_,?_,?_⟩
  · intro i j he
    have hx := h (u + tick hn i)
    change D (u + tick hn i) = D (u + tick hn j) at he
    rw [he] at hx
    exact (tick_strict hn).injective (add_left_cancel (C.unique hn hx (h _)))
  · intro i k hi he
    have hx := (C.change_held hn h (u := u) i).below he
    rcases (C.held_iff hn (h _) (j := u + tick hn i.succ)).mp hx with eq|eq
    · exact ((tick_strict hn) hi).ne (add_left_cancel eq)
    rw [add_assoc] at eq
    exact later hn hi (add_left_cancel eq)
  intro X Y hc
  have hs := C.cut_separates hn hc
  exact ⟨C.avoids hn h hs,C.avoids hn h (C.opposite hs)⟩

/-- Any nine-term real factorization with a lift of dimension at most four
gives a common sign word and slope order, and a report for every key. -/
theorem of_four (p : Odd.Pair n 9) (hn : 25 ≤ n) (hd : finrank ℝ p.dir ≤ 4) : Evidence := by
  obtain ⟨C⟩ := chart_exists p hn hd
  choose D hD using C.spoke (by omega)
  refine ⟨C.plus,C.slope,C.sorted,?_⟩
  intro key
  obtain ⟨u,_,hu⟩ := univ.exists_min_image (fun i => key (D i)) univ_nonempty
  refine ⟨initial hn D u,C.report hn D hD u,?_⟩
  intro i
  rw [initial,show tick hn 0 = 0 by rfl,add_zero]
  exact hu _ (mem_univ _)


end RankCompetition.NR01.Gale
