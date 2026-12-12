import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic

namespace MF25.QuarterConic

/-- The two reductions modulo five force all coordinates to be divisible by five. -/
theorem divisible (x y z : ℤ) (he : 10 * x ^ 2 = 3 * y ^ 2 + 30 * z ^ 2) :
    (5 : ℤ) ∣ x ∧ (5 : ℤ) ∣ y ∧ (5 : ℤ) ∣ z := by
  have first : ∀ a b c : ZMod 5, 10 * a ^ 2 = 3 * b ^ 2 + 30 * c ^ 2 → b = 0 := by
    decide
  have hy : (5 : ℤ) ∣ y := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd y 5).mp
    exact first x y z (by
      have h := congrArg (fun t : ℤ => (t : ZMod 5)) he
      push_cast at h
      exact h)
  obtain ⟨v, hv⟩ := hy
  rw [hv] at he
  have red : 2 * x ^ 2 = 15 * v ^ 2 + 6 * z ^ 2 := by
    apply mul_left_cancel₀ (by decide : (5 : ℤ) ≠ 0)
    linear_combination he
  have second : ∀ a b c : ZMod 5, 2 * a ^ 2 = 15 * b ^ 2 + 6 * c ^ 2 → a = 0 ∧ c = 0 := by
    decide
  have hmod := second x v z (by
    have h := congrArg (fun t : ℤ => (t : ZMod 5)) red
    push_cast at h
    exact h)
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd x 5).mp hmod.1, ⟨v, hv⟩,
    (ZMod.intCast_zmod_eq_zero_iff_dvd z 5).mp hmod.2⟩

/-- Infinite descent on the sum of the three absolute values. -/
theorem only_zero (x y z : ℤ) (he : 10 * x ^ 2 = 3 * y ^ 2 + 30 * z ^ 2) :
    x = 0 ∧ y = 0 ∧ z = 0 := by
  generalize hn : x.natAbs + y.natAbs + z.natAbs = n
  induction n using Nat.strong_induction_on generalizing x y z with
  | h n ih =>
    by_cases hzero : n = 0
    · omega
    obtain ⟨⟨u, rfl⟩, ⟨v, rfl⟩, ⟨w, rfl⟩⟩ := divisible x y z he
    have red : 10 * u ^ 2 = 3 * v ^ 2 + 30 * w ^ 2 := by
      apply mul_left_cancel₀ (by decide : (25 : ℤ) ≠ 0)
      linear_combination he
    have hlt : u.natAbs + v.natAbs + w.natAbs < n := by omega
    obtain ⟨hu, hv, hw⟩ := ih _ hlt u v w red rfl
    simp [hu, hv, hw]

#print axioms divisible
#print axioms only_zero

end MF25.QuarterConic
