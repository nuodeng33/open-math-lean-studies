import Mathlib.Tactic
import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.Norm.Basic

namespace MF25.ReflectionTenth31

variable {K : Type*} [Field K]

/-- Taking norms of a proposed square root and removing the even power
would give a square root in the base field. -/
theorem odd_descent {F : Type*} [Field F] [Algebra F K]
    (ho : Odd (Module.finrank F K)) (a : F) (ha : ∀ z : F, z ^ 2 ≠ a) :
    ∀ z : K, z ^ 2 ≠ algebraMap F K a := by
  intro z hz
  have h0 : a ≠ 0 := by
    intro h
    exact ha 0 (by simp [h])
  obtain ⟨m, hm⟩ := ho
  have h := congrArg (Algebra.norm F) hz
  rw [map_pow, Algebra.norm_algebraMap, hm] at h
  apply ha (Algebra.norm F z / a ^ m)
  rw [div_pow, div_eq_iff (pow_ne_zero 2 (pow_ne_zero m h0)), h, pow_add, pow_one,
    mul_comm 2 m, pow_mul, mul_comm]

local instance : Fact (Nat.Prime 31) := ⟨by decide⟩

set_option maxHeartbeats 1000000 in
/-- The three nonsquares modulo 31 remain nonsquares in every odd-degree extension. -/
theorem nonsquares [Algebra (ZMod 31) K] (ho : Odd (Module.finrank (ZMod 31) K)) :
    (∀ z : K, z ^ 2 ≠ 60) ∧ (∀ z : K, z ^ 2 ≠ 2130) ∧ (∀ z : K, z ^ 2 ≠ -924) := by
  have h₁ := odd_descent ho (60 : ZMod 31) (by decide)
  have h₂ := odd_descent ho (2130 : ZMod 31) (by decide)
  have h₃ := odd_descent ho (-924 : ZMod 31) (by decide)
  simp only [map_neg, map_ofNat] at h₁ h₂ h₃
  exact ⟨h₁, h₂, h₃⟩

theorem binary_exclusion (h₁ : ∀ z : K, z ^ 2 ≠ 60) (h₂ : ∀ z : K, z ^ 2 ≠ 2130)
    (d x : K) (he : 30 * d ^ 2 + 30 * d * x + 7 * x ^ 2 = 0 ∨
      30 * d ^ 2 - 60 * d * x - 41 * x ^ 2 = 0) : d = 0 ∧ x = 0 := by
  have hx : x = 0 := by
    by_contra hn
    rcases he with he | he
    · apply h₁ ((60 * d + 30 * x) / x)
      rw [div_pow, div_eq_iff (pow_ne_zero 2 hn)]
      linear_combination 120 * he
    · apply h₂ ((30 * d - 30 * x) / x)
      rw [div_pow, div_eq_iff (pow_ne_zero 2 hn)]
      linear_combination 30 * he
  have h30 : (30 : K) ≠ 0 := by
    intro h
    apply h₁ 0
    linear_combination -2 * h
  have hd : 30 * d ^ 2 = 0 := by simpa [hx] using he
  refine ⟨?_, hx⟩
  by_contra hn
  exact mul_ne_zero h30 (pow_ne_zero 2 hn) hd

theorem unary_exclusion (h₃ : ∀ z : K, z ^ 2 ≠ -924) (d : K) :
    30 * d ^ 2 - 6 * d + 8 ≠ 0 := by
  intro he
  apply h₃ (60 * d - 6)
  linear_combination 120 * he

#print axioms odd_descent
#print axioms nonsquares
#print axioms binary_exclusion
#print axioms unary_exclusion

end MF25.ReflectionTenth31
