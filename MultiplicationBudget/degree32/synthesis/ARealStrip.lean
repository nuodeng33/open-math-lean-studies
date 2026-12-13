import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace MF25.ARealStrip

def D (s : ℝ) := 6*s^2 + 3*s - 1
def F (A B C s : ℝ) := (A+B*s)*D s - C*s*(s+1)

/-- Four fixed samples suffice, with positive weights independent of A, B and C. -/
theorem weighted_samples (A B C : ℝ) :
    6*F A B C (-1) + 8*F A B C (-1/2) + 12*F A B C 0 + F A B C 1 = 0 := by
  unfold F D
  ring

theorem both_signs {A B C : ℝ} (hn : A ≠ 0 ∨ B ≠ 0 ∨ C ≠ 0) :
    (∃ x : ℝ, 0 < F A B C x) ∧ (∃ y : ℝ, F A B C y < 0) := by
  have nz : ¬ (F A B C (-1) = 0 ∧ F A B C 0 = 0 ∧ F A B C 1 = 0) := by
    rintro ⟨h₁, h₂, h₃⟩
    unfold F D at h₁ h₂ h₃
    rcases hn with ha | hb | hc
    · apply ha; linarith
    · apply hb; linarith
    · apply hc; linarith
  have hw := weighted_samples A B C
  constructor
  · by_contra! h
    apply nz
    have h₁ := h (-1)
    have h₂ := h (-1/2)
    have h₃ := h 0
    have h₄ := h 1
    exact ⟨by linarith, by linarith, by linarith⟩
  · by_contra! h
    apply nz
    have h₁ := h (-1)
    have h₂ := h (-1/2)
    have h₃ := h 0
    have h₄ := h 1
    exact ⟨by linarith, by linarith, by linarith⟩

theorem no_common_root {s : ℝ} (hs : D s = 0) : s*(s+1) ≠ 0 := by
  intro h
  rcases mul_eq_zero.mp h with hz | hz
  · subst s; norm_num [D] at hs
  · have hm : s = -1 := by linarith
    rw [hm] at hs
    norm_num [D] at hs

theorem distinct_values {x y : ℝ} (hx : D x = 0) (hy : D y = 0) (hn : x ≠ y) :
    (x-1)*(2*x+1)/(x+1) ≠ (y-1)*(2*y+1)/(y+1) := by
  intro he
  have hc := (div_eq_div_iff (right_ne_zero_of_mul (no_common_root hx))
    (right_ne_zero_of_mul (no_common_root hy))).mp he
  unfold D at hx hy
  apply hn
  linear_combination ((y+1)*hx - (x+1)*hy - 3*hc)/4

#print axioms weighted_samples
#print axioms both_signs
#print axioms no_common_root
#print axioms distinct_values

end MF25.ARealStrip
