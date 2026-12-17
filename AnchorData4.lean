module

public import ExactAnchor

@[expose] public section

namespace IE28

def quotient4 : Fin 4 → ℚ := ![18, 56, 109, 192]
def scale4 : ℚ := (-4/3)
def anchorRows4 : Fin 5 → Fin 3 → ℚ := ![
  ![(2/3), (10/9), (80/27)],
  ![0, 0, 0],
  ![(-2/3), (-35/9), (-1280/27)],
  ![(-4/3), (-95/9), (-5140/27)],
  ![(-2), (-20), (-480)]]
def anchorResiduals4 : Fin 5 → ℚ := ![24, 0, (-8408/3), (-16936), (-57096)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem checkedData4 : ∀ j : Fin 5,
    checkAnchor (Fin.cons 1 (anchorRows4 j)) (j.val : ℚ) (anchorResiduals4 j) := by
  unfold checkAnchor
  decide +kernel

theorem quotientData4 : (∀ i : Fin 4, 0 < quotient4 i) ∧ scale4 ≠ 0 ∧
    ∀ j : Fin 5, anchorResiduals4 j =
      scale4 * (((j.val : ℚ)-1) * ∑ i : Fin 4, quotient4 i * (j.val : ℚ)^i.val) := by
  decide +kernel

#print axioms IE28.checkedData4
#print axioms IE28.quotientData4

end IE28
