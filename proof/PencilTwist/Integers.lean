module

public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Data.ZMod.Basic

@[expose] public section

namespace MF25.QuarterAnisotropic

/-- The right pair vanishes modulo five. After one cancellation of five,
the left pair also vanishes modulo five. -/
theorem divisible (x y u v : ℤ) (he : 10 * (x ^ 2 - 3 * y ^ 2) = 3 * (u ^ 2 - 2 * v ^ 2)) :
    (5 : ℤ) ∣ x ∧ (5 : ℤ) ∣ y ∧ (5 : ℤ) ∣ u ∧ (5 : ℤ) ∣ v := by
  have first : ∀ a b : ZMod 5, 0 = 3 * (a ^ 2 - 2 * b ^ 2) → a = 0 ∧ b = 0 := by
    decide
  have huv := first u v (by
    have h := congrArg (fun t : ℤ => (t : ZMod 5)) he
    push_cast at h
    rw [show (10 : ZMod 5) = 0 by decide, zero_mul] at h
    exact h)
  obtain ⟨p, hp⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd u 5).mp huv.1
  obtain ⟨q, hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd v 5).mp huv.2
  rw [hp, hq] at he
  have red : 2 * (x ^ 2 - 3 * y ^ 2) = 15 * (p ^ 2 - 2 * q ^ 2) := by
    apply mul_left_cancel₀ (by decide : (5 : ℤ) ≠ 0)
    linear_combination he
  have second : ∀ a b : ZMod 5, 2 * (a ^ 2 - 3 * b ^ 2) = 0 → a = 0 ∧ b = 0 := by
    decide
  have hxy := second x y (by
    have h := congrArg (fun t : ℤ => (t : ZMod 5)) red
    push_cast at h
    rw [show (15 : ZMod 5) = 0 by decide, zero_mul] at h
    exact h)
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd x 5).mp hxy.1,
    (ZMod.intCast_zmod_eq_zero_iff_dvd y 5).mp hxy.2, ⟨p, hp⟩, ⟨q, hq⟩⟩

/-- Descend on the sum of the absolute values of all four coordinates. -/
theorem only_zero (x y u v : ℤ) (he : 10 * (x ^ 2 - 3 * y ^ 2) = 3 * (u ^ 2 - 2 * v ^ 2)) :
    x = 0 ∧ y = 0 ∧ u = 0 ∧ v = 0 := by
  generalize hn : x.natAbs + y.natAbs + u.natAbs + v.natAbs = n
  induction n using Nat.strong_induction_on generalizing x y u v with
  | ind n ih =>
    by_cases hzero : n = 0
    · omega
    obtain ⟨⟨a, rfl⟩, ⟨b, rfl⟩, ⟨p, rfl⟩, ⟨q, rfl⟩⟩ := divisible x y u v he
    have red : 10 * (a ^ 2 - 3 * b ^ 2) = 3 * (p ^ 2 - 2 * q ^ 2) := by
      apply mul_left_cancel₀ (by decide : (25 : ℤ) ≠ 0)
      linear_combination he
    have hlt : a.natAbs + b.natAbs + p.natAbs + q.natAbs < n := by omega
    obtain ⟨ha, hb, hp, hq⟩ := ih _ hlt a b p q red rfl
    simp [ha, hb, hp, hq]

#print axioms divisible
#print axioms only_zero

end MF25.QuarterAnisotropic
