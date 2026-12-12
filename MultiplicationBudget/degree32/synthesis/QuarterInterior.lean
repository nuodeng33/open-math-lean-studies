import Mathlib.Tactic

namespace MF25.QuarterInterior

variable {F : Type*} [Field F]

theorem cubic_recovery (U V L t d R : F) (hU : U ≠ 0) (hV : V ≠ 0) :
    (U = d * t ^ 2 ∧ V = d * t ∧ L = R ^ 3 / t) ↔
    (t = U / V ∧ d = V ^ 2 / U ∧ R ^ 3 = L * U / V) := by
  constructor
  · rintro ⟨hu, hv, hl⟩
    have ht : t ≠ 0 := right_ne_zero_of_mul (hv ▸ hV : d * t ≠ 0)
    have hratio : t = U / V := by
      rw [eq_div_iff hV, hu, hv]
      ring
    refine ⟨hratio, ?_, ?_⟩
    · rw [eq_div_iff hU, hu, hv]
      ring
    · rw [mul_div_assoc, ← hratio, hl, div_mul_cancel₀ _ ht]
  · rintro ⟨ht, hd, hr⟩
    rw [ht, hd, hr]
    constructor
    · field_simp
    constructor <;> field_simp

theorem cubic_nonzero (U V L t d R : F) (hU : U ≠ 0) (hV : V ≠ 0) (hL : L ≠ 0)
    (h : t = U / V ∧ d = V ^ 2 / U ∧ R ^ 3 = L * U / V) :
    t ≠ 0 ∧ d ≠ 0 ∧ R ≠ 0 := by
  obtain ⟨ht, hd, hr⟩ := h
  rw [ht, hd]
  refine ⟨div_ne_zero hU hV, div_ne_zero (pow_ne_zero _ hV) hU, ?_⟩
  intro hz
  exact div_ne_zero (mul_ne_zero hL hU) hV (by simpa [hz] using hr.symm)

theorem square_recovery (U V Z t d Q : F) (hU : U ≠ 0) (hV : V ≠ 0) (hZ : Z ≠ 0) :
    (U = d * t ^ 3 ∧ V = d * t ^ 2 ∧ Z = Q ^ 2 / (d * t)) ↔
    (t = U / V ∧ d = V ^ 3 / U ^ 2 ∧ Q ^ 2 = Z * V ^ 2 / U) := by
  constructor
  · rintro ⟨hu, hv, hz⟩
    have hdt : d * t ≠ 0 := by
      intro h
      exact hZ (by rw [hz, h, div_zero])
    have hratio : t = U / V := by
      rw [eq_div_iff hV, hu, hv]
      ring
    have hprod : d * t = V ^ 2 / U := by
      rw [eq_div_iff hU, hu, hv]
      ring
    refine ⟨hratio, ?_, ?_⟩
    · rw [eq_div_iff (pow_ne_zero 2 hU), hu, hv]
      ring
    · rw [mul_div_assoc, ← hprod, hz, div_mul_cancel₀ _ hdt]
  · rintro ⟨ht, hd, hq⟩
    rw [ht, hd, hq]
    constructor
    · field_simp
    constructor <;> field_simp

theorem square_nonzero (U V Z t d Q : F) (hU : U ≠ 0) (hV : V ≠ 0) (hZ : Z ≠ 0)
    (h : t = U / V ∧ d = V ^ 3 / U ^ 2 ∧ Q ^ 2 = Z * V ^ 2 / U) :
    t ≠ 0 ∧ d ≠ 0 ∧ Q ≠ 0 := by
  obtain ⟨ht, hd, hq⟩ := h
  rw [ht, hd]
  refine ⟨div_ne_zero hU hV, div_ne_zero (pow_ne_zero _ hV) (pow_ne_zero _ hU), ?_⟩
  intro hz
  exact div_ne_zero (mul_ne_zero hZ (pow_ne_zero 2 hV)) hU (by simpa [hz] using hq.symm)

theorem interior_count :
    ((2 * 1 + 2 * 1) * 3 * 3 + (2 * 1 + 2 * 1) * 2 * 3 : ℕ) = 60 := by
  norm_num

#print axioms cubic_recovery
#print axioms cubic_nonzero
#print axioms square_recovery
#print axioms square_nonzero
#print axioms interior_count

end MF25.QuarterInterior
