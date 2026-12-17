module

public import ExactAnchor

@[expose] public section

namespace IE28

def quotient5 : Fin 5 → ℚ := ![192, 727, 1602, 2847, 5000]
def scale5 : ℚ := (5/8)
def anchorRows5 : Fin 6 → Fin 4 → ℚ := ![
  ![(1/2), (11/16), (5/4), (2635/768)],
  ![0, 0, 0, 0],
  ![(-1/2), (-37/16), (-33/2), (-186221/768)],
  ![(-1), (-25/4), (-131/2), (-69779/48)],
  ![(-3/2), (-189/16), (-657/4), (-1251207/256)],
  ![(-2), (-19), (-330), (-36965/3)]]
def anchorResiduals5 : Fin 6 → ℚ := ![(-120), 0, (277075/4), 623325, (5591025/2), 8811880]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem checkedData5 : ∀ j : Fin 6,
    checkAnchor (Fin.cons 1 (anchorRows5 j)) (j.val : ℚ) (anchorResiduals5 j) := by
  unfold checkAnchor
  decide +kernel

theorem quotientData5 : (∀ i : Fin 5, 0 < quotient5 i) ∧ scale5 ≠ 0 ∧
    ∀ j : Fin 6, anchorResiduals5 j =
      scale5 * (((j.val : ℚ)-1) * ∑ i : Fin 5, quotient5 i * (j.val : ℚ)^i.val) := by
  decide +kernel

#print axioms IE28.checkedData5
#print axioms IE28.quotientData5

end IE28
