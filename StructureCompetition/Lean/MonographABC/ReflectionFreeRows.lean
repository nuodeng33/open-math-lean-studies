module

public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
Migrated from ebd7f53001554bc0566b20fc881f3adabeaf2797
MultiplicationBudget/degree32/synthesis/ReflectionFreeRows.lean.
-/

namespace MF25.ReflectionFreeRows

variable {R : Type*} [CommRing R]
variable {P11 P10 P9 P7 α h u s r A B C F G J k l e2 e1 : R}

/-- Keep the two free coefficients through elimination. Their contributions
in row 7 cancel those in B times row 10 and A times row 9. -/
theorem eliminate
    (h11 : P11 - 2*u = α*h)
    (h10 : P10 - 2*s = -α*F + e2)
    (h9 : P9 - 2*(r + A*u) = α*(A*h - G) + e1)
    (h7 : P7 - 2*(C*u + B*s + A*r) =
      α*(C*h - J - u - (A-k)*G - (B-l)*F) + B*e2 + A*e1) :
    α*(u + J - k*G - l*F) = (C-A^2)*P11 + B*P10 + A*P9 - P7 ∧
    (2*u - P11)*(u + J - k*G - l*F) + h*((C-A^2)*P11 + B*P10 + A*P9 - P7) = 0 := by
  have he : α*(u + J - k*G - l*F) = (C-A^2)*P11 + B*P10 + A*P9 - P7 := by
    linear_combination h7 - (C-A^2)*h11 - B*h10 - A*h9
  refine ⟨he, ?_⟩
  linear_combination -(u + J - k*G - l*F)*h11 - h*he

/-- Independent translations of s and r are absorbed by e2 and e1.
Row 11 contains none of the four translated variables. -/
theorem translate (v w : R)
    (h10 : P10 - 2*s = -α*F + e2)
    (h9 : P9 - 2*(r + A*u) = α*(A*h - G) + e1)
    (h7 : P7 - 2*(C*u + B*s + A*r) =
      α*(C*h - J - u - (A-k)*G - (B-l)*F) + B*e2 + A*e1) :
    P10 - 2*(s+v) = -α*F + (e2 - 2*v) ∧
    P9 - 2*((r+w) + A*u) = α*(A*h - G) + (e1 - 2*w) ∧
    P7 - 2*(C*u + B*(s+v) + A*(r+w)) =
      α*(C*h - J - u - (A-k)*G - (B-l)*F) + B*(e2 - 2*v) + A*(e1 - 2*w) := by
  refine ⟨?_, ?_, ?_⟩
  · linear_combination h10
  · linear_combination h9
  · linear_combination h7

#print axioms eliminate
#print axioms translate

end MF25.ReflectionFreeRows
