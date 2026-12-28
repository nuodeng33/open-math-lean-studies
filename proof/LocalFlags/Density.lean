module

public import LocalFlags.Costs

@[expose] public section
namespace MultiplicationBudget.LocalFlags
open CutRanks Variations Specialization ProjectiveSections Submodule Polynomial
noncomputable section

open ReverseBounds Finset MeasureTheory

def spread (a z : ℕ) := if z ≤ 2*a then width a z else 1
def profile (a z : ℕ) := strip (level z) (spread a z)

variable {D : Finset ℕ} {a b z d : ℕ} {f : ℕ → ℝ → ℝ}

lemma spread_range (lt : a < z) : spread a z ∈ Set.Icc (0:ℝ) 1 := by
  unfold spread
  split
  next h => exact width_range lt h
  exact ⟨zero_le_one,le_rfl⟩

lemma profile_mass (lt : a < z) : (∫ t, profile a z t) = 1 :=
  strip_mass _ (spread_range lt)

lemma profile_density (lt : a < z) : Density (level z) (profile a z) :=
  strip_density _ (spread_range lt)

lemma profile_start (pos : 0 < d) (small : d ≤ threshold a b z) (ord : b ≤ a) :
    level d ≤ level z + spread a z - 2 := by
  unfold threshold at small
  unfold spread
  split
  next fit => exact start_bound pos (by omega) (by omega)
  next high =>
    have cmp := level_le (show 0 < 2*d by positivity) (show 2*d ≤ z by omega)
    rw [level_mul (by decide) pos,level_two] at cmp
    linarith

lemma profile_window (lt : a < z) {t : ℝ} (out : t ∉ Set.Ioc (level z-2) (level z)) :
    profile a z t = 0 := by
  have hx := spread_range lt
  rw [Set.mem_Ioc,not_and_or,not_lt,not_le] at out
  rcases out with low|high
  · exact strip_early hx.2 (by linarith [hx.1])
  exact strip_late _ high

lemma far_disjoint (high : 2*a < z) (j : ℕ) (pos : 0 < j) (low : j ≤ a)
    {g : ℝ → ℝ} (hg : Density (level j) g) : overlap (profile a z) g = 0 := by
  rw [profile,spread,ite_eq_right high.not_ge]
  have cmp := level_le (show 0 < 2*j by positivity) (show 2*j ≤ z by omega)
  rw [level_mul (by decide) pos,level_two] at cmp
  exact hg.disjoint le_rfl (by linarith)

theorem profile_cost (lt : a < z) (zero : f 0 = 0) (ok : ∀ j ∈ D, Density (level j) (f j)) :
    2*∑ j ∈ D, overlap (profile a z) (f j) ≤ cost D a z := by
  rcases le_or_gt z (2*a) with near|far
  · rw [profile,spread,ite_eq_left near]
    exact (affordable_overlap lt near zero ok).bound
  have bound : ∑ j ∈ D, overlap (profile a z) (f j) ≤ ∑ j ∈ D,
      if a < j then (1:ℝ) else 0 := by
    apply sum_le_sum
    intro j hj
    split
    · exact (profile_density lt).overlap_le (ok _ hj)
    next no =>
      rcases Nat.eq_zero_or_pos j with rfl|pos
      · simp [zero,overlap]
      exact (far_disjoint far j pos (le_of_not_gt no) (ok j hj)).le
  rw [sum_boole] at bound
  apply (mul_le_mul_of_nonneg_left bound (by norm_num : (0:ℝ) ≤ 2)).trans
  exact_mod_cast (show 2*(highRows D a).card ≤ cost D a z from Nat.le_add_right _ _)

end
end MultiplicationBudget.LocalFlags
