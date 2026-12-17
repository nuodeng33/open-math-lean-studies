module

public import ExactAnchor

@[expose] public section

namespace IE28

def quotient6 : Fin 6 → ℚ := ![60000, 270381, 679247, 1298288, 2207584, 3888000]
def scale6 : ℚ := (-3/250)
def anchorRows6 : Fin 7 → Fin 5 → ℚ := ![
  ![(2/5), (49/100), (56/75), (16793/12000), (585907/150000)],
  ![0, 0, 0, 0, 0],
  ![(-2/5), (-161/100), (-658/75), (-890911/12000), (-62625479/50000)],
  ![(-4/5), (-217/50), (-518/15), (-264677/600), (-421981511/37500)],
  ![(-6/5), (-819/100), (-2156/25), (-5910821/4000), (-2523938487/50000)],
  ![(-8/5), (-329/25), (-12964/75), (-1394351/375), (-497447916/3125)],
  ![(-2), (-77/4), (-910/3), (-754019/96), (-19401193/48)]]
def anchorResiduals6 : Fin 7 → ℚ := ![720, 0, (-260162097/125), (-3496909338/125), (-20886990354/125), (-16452502896/25), (-2004040935)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem checkedData6 : ∀ j : Fin 7,
    checkAnchor (Fin.cons 1 (anchorRows6 j)) (j.val : ℚ) (anchorResiduals6 j) := by
  unfold checkAnchor
  decide +kernel

theorem quotientData6 : (∀ i : Fin 6, 0 < quotient6 i) ∧ scale6 ≠ 0 ∧
    ∀ j : Fin 7, anchorResiduals6 j =
      scale6 * (((j.val : ℚ)-1) * ∑ i : Fin 6, quotient6 i * (j.val : ℚ)^i.val) := by
  decide +kernel

#print axioms IE28.checkedData6
#print axioms IE28.quotientData6

end IE28
