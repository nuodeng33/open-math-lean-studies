import HbSix

namespace HiggsBlocks

theorem no_shift (inf : Bool) (c : Fin 6) (m b : ℕ → ℕ) :
    ¬ Levels (data inf) inf c m b := by
  intro h
  have h0 := h.2.2.1
  have h1 := h.2.2.2.1
  have h2 := h.2.2.2.2
  rw [sum_six] at h0 h1
  have r0 := h.1 0 (by decide)
  have d0 := h.2.1 0 (by decide)
  have r1 := h.1 1 (by decide)
  have d1 := h.2.1 1 (by decide)
  have r2 := h.1 2 (by decide)
  have d2 := h.2.1 2 (by decide)
  have r3 := h.1 3 (by decide)
  have d3 := h.2.1 3 (by decide)
  have r4 := h.1 4 (by decide)
  have d4 := h.2.1 4 (by decide)
  have r5 := h.1 5 (by decide)
  have d5 := h.2.1 5 (by decide)
  clear h
  fin_cases c <;> cases inf <;> norm_num [data] at * <;> omega

end HiggsBlocks
