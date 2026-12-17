module

public import ExactAnchor

@[expose] public section

namespace IE28

def quotient7 : Fin 7 → ℚ := ![97200, 511229, 1458287, 3055470, 5409514, 8975125, 15882615]
def scale7 : ℚ := (7/135)
def anchorRows7 : Fin 8 → Fin 6 → ℚ := ![
  ![(1/3), (17/45), (14/27), (13237/16200), (75523/48600), (2131871/486000)],
  ![0, 0, 0, 0, 0, 0],
  ![(-1/3), (-11/9), (-152/27), (-23203/648), (-223603/648), (-25263805/3888)],
  ![(-2/3), (-148/45), (-2972/135), (-427246/2025), (-18730894/6075), (-2659141024/30375)],
  ![(-1), (-31/5), (-274/5), (-422561/600), (-8283173/600), (-3143451193/6000)],
  ![(-4/3), (-448/45), (-2960/27), (-3581696/2025), (-9786592/225), (-62759933504/30375)],
  ![(-5/3), (-131/9), (-5188/27), (-2418227/648), (-214593329/1944), (-24486417653/3888)],
  ![(-2), (-20), (-308), (-20986/3), (-725438/3), (-16105264)]]
def anchorResiduals7 : Fin 8 → ℚ := ![(-5040), 0, (663432070/9), (66709092352/45), (58995672876/5), (522694882304/9), (1909917874690/9), 632653808640]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem checkedData7 : ∀ j : Fin 8,
    checkAnchor (Fin.cons 1 (anchorRows7 j)) (j.val : ℚ) (anchorResiduals7 j) := by
  unfold checkAnchor
  decide +kernel

theorem quotientData7 : (∀ i : Fin 7, 0 < quotient7 i) ∧ scale7 ≠ 0 ∧
    ∀ j : Fin 8, anchorResiduals7 j =
      scale7 * (((j.val : ℚ)-1) * ∑ i : Fin 7, quotient7 i * (j.val : ℚ)^i.val) := by
  decide +kernel

#print axioms IE28.checkedData7
#print axioms IE28.quotientData7

end IE28
