import Mathlib.Algebra.BigOperators.Group.Finset.Lemmas
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.ZMod.Basic

namespace MF25.BBetaCritical

variable {ι : Type*} [Fintype ι]

/-- An odd residue degree contributes zero when its ramification index is one. -/
theorem even_correction (e f : ι → ℕ) (h : ∀ i, Odd (f i) → e i = 1) :
    Even (∑ i, (f i : ℤ) * ((e i : ℤ) - 1)) := by
  apply Finset.even_sum
  intro i _
  by_cases ho : Odd (f i)
  · simp [h i ho]
  · obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.mp ho
    have hf : Even (f i : ℤ) := ⟨(k : ℤ), by omega⟩
    exact hf.mul_right _

/-- An odd total degree requires an index with both factors odd.
This also holds if some individual factors vanish. -/
theorem odd_index (e f : ι → ℕ) (hs : Odd (∑ i, e i * f i)) :
    ∃ i, Odd (e i) ∧ Odd (f i) := by
  by_contra hn
  apply (Nat.not_even_iff_odd.mpr hs)
  apply Finset.even_sum
  intro i _
  by_cases he : Odd (e i)
  · have hf : ¬ Odd (f i) := fun h => hn ⟨i, he, h⟩
    exact (Nat.not_odd_iff_even.mp hf).mul_left _
  · exact (Nat.not_odd_iff_even.mp he).mul_right _

set_option maxRecDepth 4096 in
theorem quadratic_nonzero : ∀ a : ZMod 101, a^2 + 57*a + 62 ≠ 0 := by
  decide

theorem linear_nonzero {a : ZMod 101} (ha : a = -39) : 63*a + 89 ≠ 0 := by
  subst a
  decide

theorem unit_chart_g : ∀ g : ZMod 101, 77*g + 48 = 0 → g = 2 := by
  decide

theorem recover_c : ∀ c : ZMod 101, 12*c = 31 → c = 11 := by
  decide

#print axioms even_correction
#print axioms odd_index
#print axioms quadratic_nonzero
#print axioms linear_nonzero
#print axioms unit_chart_g
#print axioms recover_c

end MF25.BBetaCritical
