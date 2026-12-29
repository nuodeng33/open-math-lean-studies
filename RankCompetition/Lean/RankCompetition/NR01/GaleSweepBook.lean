module

public import RankCompetition.NR01.GaleSweepAll
public import RankCompetition.NR01.SharedThreshold

/-!
Sharp dictionary counts and two-bank stability for orders 25 through 32.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical
namespace RankCompetition.NR01.Gale.Sweep

variable {n : ℕ}

theorem minimum_width_nine (hl : 25 ≤ n) (hu : n ≤ 32) :
    ∀ j : ℕ, 1 ≤ j → (menuValue (slack n) 9 j = 0 ↔ 2 ≤ j) := by
  have h := (two_iff_exact (by omega)).mpr (predicted hl hu)
  rw [ten_prediction hl hu] at h
  exact h

theorem stable_eight_vs_nine (hl : 25 ≤ n) (hu : n ≤ 32) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ A : Fin n → Fin n → ℝ,
      dist (columns (slack n)) (columns A) ≤ ε →
      menuValue A 8 2 ≤ ε ∧ ∀ Y, Factors Y 9 → 2*ε ≤ dist (columns A) (columns Y) := by
  have h := robust_switch (by omega) (predicted hl hu)
  rw [ten_prediction hl hu] at h
  exact h

/-- For the two-bank problem one radius works for every positive menu size,
on the corresponding repeated-column tests. -/
theorem ten_gap (hl : 25 ≤ n) (hu : n ≤ 32) :
    Shared.Uniform n 8 ∧ Shared.Uniform n 9 ∧
    ∀ j : ℕ, 1 ≤ j → Shared.Separated n j 9 := by
  have he := predicted hl hu
  have h : ∀ j : ℕ, 1 ≤ j → Shared.Separated n j (prediction n-1) :=
    fun _ hj => (Shared.connected_iff (by omega) hj).mpr he
  have ht := Shared.uniform_two_less (by omega) he
  have hs := Shared.uniform_of_separated (by omega) le_rfl (h _ le_rfl)
  rw [ten_prediction hl hu] at h ht hs
  exact ⟨ht,hs,h⟩

end RankCompetition.NR01.Gale.Sweep
