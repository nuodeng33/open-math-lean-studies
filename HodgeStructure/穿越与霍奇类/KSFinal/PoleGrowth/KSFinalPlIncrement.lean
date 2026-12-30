import KSFinalPlPrices

namespace KSFinal
namespace PoleGrowth

open KSFinal.OneDet KSFinal.RamifiedJet PowerSeries
variable {K : Type*} [Field K] [Algebra ℚ K]
variable {D : Derivation ℚ K K} {x : K⟦X⟧} {s g : ℕ}

theorem before (h : first_gap D x s g) (i : ℕ) (hi : i < s) :
    ν D x (i+1) = ν D x i := by
  obtain ⟨a,ha,he⟩ := step_law D x i
  have hn := h.1.2 i hi
  rw [he] at hn
  have hu : a < 1 := by simpa using lt_of_not_ge hn
  rw [ha, Order.lt_one_iff.mp hu, add_zero]

theorem beyond (h : first_gap D x s g) (i : ℕ) (hi : s ≤ i) :
    ν D x i + 1 ≤ ν D x (i+1) := by
  obtain ⟨a,ha,he⟩ := step_law D x i
  have hs := (he 0).mp (automatic D x 0 hi h.1.1)
  rw [ha]
  exact add_le_add le_rfl (by simpa using hs)

theorem unit_increment (h : first_gap D x s g) (i : ℕ) (hi : s ≤ i) (hj : i < s + g) :
    ν D x (i+1) = ν D x i + 1 := by
  obtain ⟨a,ha,he⟩ := step_law D x i
  have hs := (he 0).mp (automatic D x 0 hi h.1.1)
  have ht := lt_of_not_ge ((he 1).not.mp (h.2 i hj))
  have hu : a = 1 := by
    cases a with
    | top => simp at ht
    | coe v =>
      rw [ENat.natCast_le_natCast] at hs
      rw [ENat.natCast_lt_natCast] at ht
      rw [show v = 1 by omega, Nat.cast_one]
  rw [ha, hu]

theorem start_cost (h : first_gap D x s g) (i : ℕ) (hi : i ≤ s) :
    ν D x i = 0 := by
  induction i with
  | zero => simp [ν, start]
  | succ i ih =>
    rw [before h i (by omega)]
    exact ih (by omega)

theorem first_interval (h : first_gap D x s g) (n : ℕ) (hn : n ≤ g) :
    ν D x (s+n) = n := by
  induction n with
  | zero => simp [start_cost h s le_rfl]
  | succ n ih =>
    rw [← Nat.add_assoc, unit_increment h (s+n) (by omega) (by omega), ih (by omega)]
    simp

end PoleGrowth
end KSFinal
