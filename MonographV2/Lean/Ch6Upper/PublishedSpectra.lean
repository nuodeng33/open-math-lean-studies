import Ch6Upper.TypicalCostSummary
import Ch6Upper.Real67Universal
import Ch6Upper.SevenEdges41And43

/-! The exact-construction entries, the complete open-image columns and
the drop in the minimum budget for density in Section 6.1. -/
namespace Ch6Upper
open MultiplicationBudget AlgebraicBoundary
open TypicalCost

theorem six_table_exact {r : ℕ} (h : r ≤ 28 ∨ r = 30) : Spectra.Universal 6 r := by
  rcases h with h | rfl
  · exact Spectra.through_twenty_eight h
  · exact Spectra.thirty

theorem seven_table_exact {r : ℕ} (h : r ≤ 40 ∨ r = 42) : Spectra.Universal 7 r := by
  rcases h with h | rfl
  · exact Real67.universal_seven_through_forty h
  · exact Seven42.universal_seven_42

theorem six_table_open (r : ℕ) :
    (interior (E 6 r)).Nonempty ↔ r ≤ 28 ∨ r = 30 ∨ r = 32 := by
  rw [interior_E_nonempty_iff_ambient]
  constructor
  · intro h
    exact Spectra.degrees_of_identity_free (Spectra.HasOpen.noIdentity h)
  · rintro (h | h | rfl)
    · exact (six_table_exact (Or.inl h)).hasOpen
    · exact (six_table_exact (Or.inr h)).hasOpen
    · exact Spectra.hasOpen_32

theorem seven_table_open (r : ℕ) :
    (interior (E 7 r)).Nonempty ↔ r ≤ 42 ∨ r = 44 := by
  rw [interior_E_nonempty_iff_ambient]
  constructor
  · intro h
    by_cases low : r ≤ 42
    · exact Or.inl low
    · exact Or.inr (MF25.SevenFlag.noIdentity_seven_ge43_only44 (by omega)
        (Spectra.HasOpen.noIdentity h))
  · rintro (h | rfl)
    · by_cases he : r = 41
      · subst r
        exact SevenEdges.hasOpen_seven_41
      · exact (seven_table_exact (by omega : r ≤ 40 ∨ r = 42)).hasOpen
    · exact (interior_E_nonempty_iff_ambient 7 44).mp CubicLine.interior_E_7_44_nonempty

theorem tau_eq_of_least_dense {m r : ℕ} (hr : 0 < r)
    (h : IsLeast {k | DenseAt k r} m) : tau r hr = m := by
  refine le_antisymm ((tau_le_iff_actual_dense r hr m).mpr h.1) ?_
  exact h.2 ((tau_le_iff_actual_dense r hr (tau r hr)).mp le_rfl)

theorem density_budgets_29_30_31 :
    tau 29 (by decide) = 7 ∧ tau 30 (by decide) = 6 ∧ tau 31 (by decide) = 7 := by
  refine ⟨tau_eq_of_least_dense _ ?_, tau_eq_of_least_dense _ Spectra.least_dense_30,
    tau_eq_of_least_dense _ ?_⟩
  · exact Spectra.dense_cost_seven (Or.inl rfl)
      (Real67.universal_seven_through_forty (by decide : 29 ≤ 40))
  · exact Spectra.dense_cost_seven (Or.inr rfl)
      (Real67.universal_seven_through_forty (by decide : 31 ≤ 40))

#print axioms six_table_exact
#print axioms seven_table_exact
#print axioms six_table_open
#print axioms seven_table_open
#print axioms density_budgets_29_30_31
end Ch6Upper
