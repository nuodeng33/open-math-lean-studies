module

public import ExactAnchor

@[expose] public section

namespace IE28

def quotient2 : Fin 2 → ℚ := ![1, 2]
def scale2 : ℚ := (-2)
def anchorRows2 : Fin 3 → Fin 1 → ℚ := ![
  ![2],
  ![0],
  ![(-2)]]
def anchorResiduals2 : Fin 3 → ℚ := ![2, 0, (-10)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem checkedData2 : ∀ j : Fin 3,
    checkAnchor (Fin.cons 1 (anchorRows2 j)) (j.val : ℚ) (anchorResiduals2 j) := by
  unfold checkAnchor
  decide +kernel

theorem quotientData2 : (∀ i : Fin 2, 0 < quotient2 i) ∧ scale2 ≠ 0 ∧
    ∀ j : Fin 3, anchorResiduals2 j =
      scale2 * (((j.val : ℚ)-1) * ∑ i : Fin 2, quotient2 i * (j.val : ℚ)^i.val) := by
  decide +kernel

#print axioms IE28.checkedData2
#print axioms IE28.quotientData2

end IE28
