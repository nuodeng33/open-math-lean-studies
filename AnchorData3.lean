module

public import ExactAnchor

@[expose] public section

namespace IE28

def quotient3 : Fin 3 → ℚ := ![2, 5, 9]
def scale3 : ℚ := 3
def anchorRows3 : Fin 4 → Fin 2 → ℚ := ![
  ![1, (5/2)],
  ![0, 0],
  ![(-1), (-19/2)],
  ![(-2), (-26)]]
def anchorResiduals3 : Fin 4 → ℚ := ![(-6), 0, 144, 588]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem checkedData3 : ∀ j : Fin 4,
    checkAnchor (Fin.cons 1 (anchorRows3 j)) (j.val : ℚ) (anchorResiduals3 j) := by
  unfold checkAnchor
  decide +kernel

theorem quotientData3 : (∀ i : Fin 3, 0 < quotient3 i) ∧ scale3 ≠ 0 ∧
    ∀ j : Fin 4, anchorResiduals3 j =
      scale3 * (((j.val : ℚ)-1) * ∑ i : Fin 3, quotient3 i * (j.val : ℚ)^i.val) := by
  decide +kernel

#print axioms IE28.checkedData3
#print axioms IE28.quotientData3

end IE28
