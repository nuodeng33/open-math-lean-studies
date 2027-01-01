import LegendreGridCharacter
import Mathlib.Algebra.GroupWithZero.Units.Equiv

namespace LegendreGrid

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

def ratio (a b : F) (hab : b ≠ a) : F ≃ F :=
  (Equiv.subRight b).trans ((⟨Inv.inv, Inv.inv, inv_inv, inv_inv⟩ : F ≃ F).trans
    ((Equiv.mulLeft₀ (b-a) (sub_ne_zero.mpr hab)).trans (Equiv.addLeft 1)))

theorem ratio_value (a b x : F) (hab : b ≠ a) :
    χ (ratio a b hab x) = χ (x-a) * χ (x-b) + if x = b then 1 else 0 := by
  change χ (1 + (b-a) * (x-b)⁻¹) = _
  by_cases hx : x = b
  · subst x; simp [chi_zero, chi_one]
  rw [ite_eq_right hx, add_zero]
  have hxb := sub_ne_zero.mpr hx
  have hh : (1 + (b-a) * (x-b)⁻¹) * (x-b) = x-a := by
    rw [add_mul, mul_assoc, inv_mul_cancel₀ hxb]
    ring
  rw [← hh, chi_mul, mul_assoc, norm_of hxb, mul_one]

theorem two_sums (h : ringChar F ≠ 2) (a b : F) :
    ∑ x : F, χ (x-a) * χ (x-b) =
      (if a = b then (Fintype.card F : ℤ) else 0) - 1 := by
  by_cases ha : a = b
  · subst b
    have hp : ∀ x : F, χ (x-a) * χ (x-a) = 1 - if x = a then 1 else 0 := by
      intro x
      by_cases hxa : x = a
      · subst x; simp [chi_zero]
      rw [ite_eq_right hxa, sub_zero, norm_of (sub_ne_zero.mpr hxa)]
    simp_rw [hp]
    rw [Finset.sum_sub_distrib]
    simp
  have hsum := (ratio a b (Ne.symm ha)).sum_comp χ
  simp_rw [ratio_value] at hsum
  rw [Finset.sum_add_distrib, chi_sum h] at hsum
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hsum
  rw [ite_eq_right ha]
  linarith

end LegendreGrid
