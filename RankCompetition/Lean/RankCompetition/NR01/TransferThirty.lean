module

public import RankCompetition.NR01.TransferThirtyImpossible

/-! Exact nonnegative rank ten at order thirty for
unrestricted real nonnegative factorizations. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace RankCompetition.NR01.Odd

theorem lower_30 {r : ℕ} (h : Factors (slack 30) r) : 10 ≤ r := by
  by_contra! hr
  exact Thirty.no_width_nine (h.pad (s := 9) (by omega))

theorem exact_30 : Exact 30 10 := by
  have h := upper 30 (by decide)
  rw [show prediction 30 = 10 by decide] at h
  exact ⟨h,fun _ h => lower_30 h⟩

end RankCompetition.NR01.Odd
