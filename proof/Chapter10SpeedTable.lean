module

public import Chapter10VelocityTest

/-! Squared residues identify a unique unordered pair independently of the
cube-root class. A decoder reduces the separation test to 40 evaluations. -/
@[expose] public section
namespace StructureCompetition.Physical45.Radial.FiveReduction
open Marks45 Transition45
noncomputable section

def pairLeft : Fin 10 → K := ![1008, 1008, 1008, 1008, 1085, 1085, 1085, 1549, 1549, 2022]
def pairRight : Fin 10 → K := ![1085, 1549, 2022, 2399, 1549, 2022, 2399, 2022, 2399, 2399]
def pairValues : Fin 10 → Fin 4 → K :=
  ![![2901, 446, 1630, 2481],
    ![2837, 2101, 2700, 1464],
    ![470, 1096, 2438, 1544],
    ![2589, 857, 283, 1534],
    ![1210, 260, 1348, 1633],
    ![2658, 835, 1467, 522],
    ![2225, 1072, 2485, 2073],
    ![1763, 1775, 583, 1364],
    ![411, 1294, 797, 608],
    ![409, 606, 168, 50]]

def pairIndex (z : K) : Fin 10 :=
  if z = 256 ∨ z = 560 ∨ z = 2430 ∨ z = 491 then 0 else
  if z = 566 ∨ z = 780 ∨ z = 417 ∨ z = 2218 then 1 else
  if z = 2125 ∨ z = 2329 ∨ z = 1915 ∨ z = 747 then 2 else
  if z = 2572 ∨ z = 2282 ∨ z = 1330 ∨ z = 2054 then 3 else
  if z = 2683 ∨ z = 509 ∨ z = 2730 ∨ z = 551 then 4 else
  if z = 2907 ∨ z = 62 ∨ z = 2260 ∨ z = 1203 then 5 else
  if z = 476 ∨ z = 2803 ∨ z = 2853 ∨ z = 588 then 6 else
  if z = 1564 ∨ z = 265 ∨ z = 1517 ∨ z = 2367 then 7 else
  if z = 2652 ∨ z = 78 ∨ z = 2220 ∨ z = 2122 then 8 else
  9

theorem value_nonzero : ∀ j : Fin 10, ∀ i : Fin 4, pairValues j i ≠ 0 := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem value_key : ∀ j : Fin 10, ∀ i : Fin 4, pairIndex (pairValues j i ^ 2) = j := by
  decide +kernel

def pairLabel (b c : K) (j : Fin 10) :=
  (b = pairLeft j ∧ c = pairRight j) ∨ (b = pairRight j ∧ c = pairLeft j)

#print axioms value_key
#print axioms value_nonzero
end
end StructureCompetition.Physical45.Radial.FiveReduction
