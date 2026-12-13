import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

namespace MF25.AExterior

/-- Only the first entry of the first table is needed. In the second
table, a tie between the two middle entries is split at 17d = 18c. -/
theorem cover (a b c d : ℝ) (hpos : 0 < a ∨ 0 < b ∨ 0 < c ∨ 0 < d) :
    (a/7 > b/9 ∧ a/7 > c/10 ∧ a/7 > d/12) ∨
    (b/26 > a/24 ∧ b/26 > c/27 ∧ b/26 > d/29) ∨
    (c/27 > a/24 ∧ c/27 > b/26 ∧ c/27 > d/29) ∨
    (d > c ∧ 11*d > 12*b ∧ 11*d > 12*a) ∨
    (c > a ∧ 18*c > 17*b ∧ 18*c > 17*d) := by
  let n := max (max (a/24) (b/26)) (max (c/27) (d/29))
  have na : a/24 ≤ n := le_max_of_le_left (le_max_left _ _)
  have nb : b/26 ≤ n := le_max_of_le_left (le_max_right _ _)
  have nc : c/27 ≤ n := le_max_of_le_right (le_max_left _ _)
  have nd : d/29 ≤ n := le_max_of_le_right (le_max_right _ _)
  have hn : 0 < n := by rcases hpos with h | h | h | h <;> linarith
  rcases na.eq_or_lt with hA | hA
  · left
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  right
  rcases nd.eq_or_lt with hD | hD
  · right; right; left
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  have hmax : n = max (b/26) (c/27) := by
    apply le_antisymm _ (max_le nb nc)
    by_contra! h
    have hlt : max (max (a/24) (b/26)) (max (c/27) (d/29)) < n :=
      max_lt (max_lt hA (lt_of_le_of_lt (le_max_left _ _) h))
        (max_lt (lt_of_le_of_lt (le_max_right _ _) h) hD)
    exact lt_irrefl n hlt
  rcases lt_trichotomy (b/26) (c/27) with h | h | h
  · rw [max_eq_right h.le] at hmax
    exact Or.inr (Or.inl ⟨hA.trans_eq hmax, h, hD.trans_eq hmax⟩)
  · right; right
    rw [max_eq_right h.le] at hmax
    rcases lt_or_ge (17*d) (18*c) with hcut | hcut
    · right
      refine ⟨?_, ?_, hcut⟩ <;> linarith
    · left
      refine ⟨?_, ?_, ?_⟩ <;> linarith
  · rw [max_eq_left h.le] at hmax
    exact Or.inl ⟨hA.trans_eq hmax, h, hD.trans_eq hmax⟩

#print axioms cover

end MF25.AExterior
