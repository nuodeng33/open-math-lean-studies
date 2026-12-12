import Mathlib.Tactic

namespace MF25.ABCConormal

variable {K : Type*} [Field K]

/-- A common projective root forces the binary quadratic resultant to vanish. -/
theorem resultant_zero (a b c d e f x y : K) (hne : x ≠ 0 ∨ y ≠ 0)
    (h₁ : a*x^2 + b*x*y + c*y^2 = 0) (h₂ : d*x^2 + e*x*y + f*y^2 = 0) :
    (a*f - c*d)^2 - (a*e - b*d)*(b*f - c*e) = 0 := by
  let P := a*f - c*d
  let Q := a*e - b*d
  let S := b*f - c*e
  have hx : x*(P*x + S*y) = 0 := by
    unfold P S
    linear_combination f*h₁ - c*h₂
  have hy : y*(Q*x + P*y) = 0 := by
    unfold P Q
    linear_combination a*h₂ - d*h₁
  have hm : Q*x^2 = S*y^2 := by
    unfold Q S
    linear_combination e*h₁ - b*h₂
  change P^2 - Q*S = 0
  rcases hne with h | h
  · have hl := (mul_eq_zero.mp hx).resolve_left h
    apply mul_right_cancel₀ (pow_ne_zero 2 h)
    linear_combination (P*x - S*y)*hl - S*hm
  · have hl := (mul_eq_zero.mp hy).resolve_left h
    apply mul_right_cancel₀ (pow_ne_zero 2 h)
    linear_combination (P*y - Q*x)*hl + Q*hm

/-- A nonsingular pair of slots cannot both vanish for nontrivial coefficients. -/
theorem slot_nonzero (B3 Bk C3 Ck s t : K) (hdet : B3*Ck - C3*Bk ≠ 0)
    (hne : s ≠ 0 ∨ t ≠ 0) (h3 : s*B3 + t*C3 = 0) : s*Bk + t*Ck ≠ 0 := by
  intro hk
  rcases hne with hs | ht
  · apply mul_ne_zero hs hdet
    linear_combination Ck*h3 - C3*hk
  · apply mul_ne_zero ht hdet
    linear_combination B3*hk - Bk*h3

/-- Only slots 3, 5 and 6 are constrained. All other slots are arbitrary. -/
theorem conormal_slots {ι : Type*} (B C : ι → K) (i3 i5 i6 : ι) (s t : K)
    (h35 : B i3*C i5 - C i3*B i5 ≠ 0) (h36 : B i3*C i6 - C i3*B i6 ≠ 0)
    (hne : s • B + t • C ≠ 0) (h3 : (s • B + t • C) i3 = 0) :
    (s • B + t • C) i5 ≠ 0 ∧ (s • B + t • C) i6 ≠ 0 := by
  have hst : s ≠ 0 ∨ t ≠ 0 := by
    by_contra! h
    simp [h.1, h.2] at hne
  exact ⟨slot_nonzero _ _ _ _ s t h35 hst h3, slot_nonzero _ _ _ _ s t h36 hst h3⟩

#print axioms resultant_zero
#print axioms slot_nonzero
#print axioms conormal_slots

end MF25.ABCConormal
