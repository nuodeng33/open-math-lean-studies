import SymCostCommon

namespace SymCost
open Finset

theorem elite_3 : Elite 3 24 := by
  intro a ha
  have hx : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 := by omega
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [room,sum_range_succ,sum_range_zero] <;> decide

theorem elite_5 : Elite 5 360 := by
  intro a ha
  have hx : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 ∨ a=8 ∨ a=9 ∨ a=10 := by omega
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [room,sum_range_succ,sum_range_zero] <;> decide

variable {r D k : ℕ}

theorem six_unrestricted (w : Common 6 3 r D k) :
    5*r ≤ 2*D ∧ (5*r=2*D → D ≤ k) := by
  have h := dimension_bound w (by decide : 6 = 2*3) elite_3
  rw [show Nat.choose 6 3=20 by decide] at h
  exact ⟨by omega,fun he => saturated_grade w rfl elite_3 (by
    rw [show Nat.choose 6 3=20 by decide];omega)⟩

theorem ten_unrestricted (w : Common 10 5 r D k) :
    7*r ≤ 2*D ∧ (7*r=2*D → D ≤ k) := by
  have h := dimension_bound w (by decide : 10 = 2*5) elite_5
  rw [show Nat.choose 10 5=252 by decide] at h
  exact ⟨by omega,fun he => saturated_grade w rfl elite_5 (by
    rw [show Nat.choose 10 5=252 by decide];omega)⟩

end SymCost
