import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace FibreEuler

/-- Relative hard Lefschetz reflects a summand contributing in middle degree
    to an even degree with the same multiplicity. -/
theorem middle (parts : ℤ → ℤ → ℕ)
    (reflect : ∀ i j, parts i j = parts (-i) j)
    (vanish : ∀ i j k : ℤ, i+j = 2*k → k ≠ 0 → parts i j = 0)
    {i j : ℤ} (balance : i+j = 0) (h : parts i j ≠ 0) :
    i = 0 ∧ j = 0 := by
  have hz : i = 0 := by
    by_contra hn
    apply h
    rw [reflect]
    exact vanish (-i) j (-i) (by omega) (by omega)
  omega

/-- A paired odd contribution would already consume two dimensions.
    The input nonnegativity is the geometric Euler inequality on the base. -/
theorem oddFree (even paired : ℕ) (one : even = 1) (euler : 2*paired ≤ even) :
    paired = 0 := by omega

theorem point {W : Type*} (isPoint : W → Prop) (v : W)
    (parts : ℤ → ℤ → ℕ)
    (reflect : ∀ i j, parts i j = parts (-i) j)
    (vanish : ∀ i j k : ℤ, i+j = 2*k → k ≠ 0 → parts i j = 0)
    {i j : ℤ} (balance : i+j = 0) (one : parts i j = 1)
    (paired : ℕ) (euler : 2*paired ≤ parts 0 0)
    (chi : ℤ)
    (bounds : (parts 0 0:ℤ)-2*paired ≤ chi ∧ chi ≤ (parts 0 0:ℤ))
    (unit : chi = 1 → isPoint v) : isPoint v := by
  obtain ⟨rfl,rfl⟩ := middle parts reflect vanish balance (by omega : parts i j ≠ 0)
  have hz := oddFree _ _ one euler
  exact unit (by omega)

end FibreEuler