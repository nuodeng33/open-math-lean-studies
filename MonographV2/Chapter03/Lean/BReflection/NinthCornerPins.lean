import BReflection.NinthConsumeBatch01

import BReflection.NinthConsumeBatch02

import BReflection.NinthConsumeBatch03

import BReflection.NinthConsumeBatch04

import BReflection.NinthConsumeBatch05

import BReflection.NinthConsumeBatch06

import BReflection.NinthConsumeBatch08

import BReflection.NinthConsumeBatch09

import BReflection.NinthConsumeBatch10

import BReflection.NinthConsumeBatch11

import BReflection.NinthConsumeBatch12

import BReflection.NinthConsumeBatch13

import BReflection.NinthConsumeBatch14

namespace MultiplicationBudget.BReflection.Ninth
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 12000000


theorem pin_rf00 {K : Type*} [Field K] [CharP K 31] (z : Fin 10→K) (hc2 : z 2=1) (hc0 : z 0=0) (hc9 : z 9=1)
    (hz : ∀ j,evalTerms (chartTerms mode_a116 j) z=0) :
    ∀ i : Fin 10,i≠2→ i≠9→ z i=0 := by
  intro i h1 h2
  fin_cases i

  · exact hc0

  · by_contra h; exact reject_a116 z hc2 hc0 hc9 h hz

  · exact False.elim (h1 rfl)

  · by_contra h; exact reject_a120 z hc2 hc0 hc9 h hz

  · by_contra h; exact reject_a121 z hc2 hc0 hc9 h hz

  · by_contra h; exact reject_a118 z hc2 hc0 hc9 h hz

  · by_contra h; exact reject_a119 z hc2 hc0 hc9 h hz

  · by_contra h; exact reject_a115 z hc2 hc0 hc9 h hz

  · by_contra h; exact reject_a117 z hc2 hc0 hc9 h hz

  · exact False.elim (h2 rfl)

#print axioms pin_rf00

theorem pin_xs10 {K : Type*} [Field K] [CharP K 31] (z : Fin 10→K) (hc2 : z 2=0) (hc0 : z 0=0) (hc8 : z 8=1) (hc6 : z 6=0) (hc4 : z 4=1)
    (hz : ∀ j,evalTerms (chartTerms mode_a147 j) z=0) :
    ∀ i : Fin 10,i≠8→ i≠4→ z i=0 := by
  intro i h1 h2
  fin_cases i

  · exact hc0

  · by_contra h; exact reject_a147 z hc2 hc0 hc8 hc6 hc4 h hz

  · exact hc2

  · by_contra h; exact reject_a150 z hc2 hc0 hc8 hc6 hc4 h hz

  · exact False.elim (h2 rfl)

  · by_contra h; exact reject_a149 z hc2 hc0 hc8 hc6 hc4 h hz

  · exact hc6

  · by_contra h; exact reject_a146 z hc2 hc0 hc8 hc6 hc4 h hz

  · exact False.elim (h1 rfl)

  · by_contra h; exact reject_a148 z hc2 hc0 hc8 hc6 hc4 h hz

#print axioms pin_xs10

theorem pin_vs00 {K : Type*} [Field K] [CharP K 31] (z : Fin 10→K) (hc2 : z 2=0) (hc0 : z 0=0) (hc8 : z 8=1) (hc3 : z 3=1)
    (hz : ∀ j,evalTerms (chartTerms mode_a137 j) z=0) :
    ∀ i : Fin 10,i≠8→ i≠3→ z i=0 := by
  intro i h1 h2
  fin_cases i

  · exact hc0

  · by_contra h; exact reject_a137 z hc2 hc0 hc8 hc3 h hz

  · exact hc2

  · exact False.elim (h2 rfl)

  · by_contra h; exact reject_a141 z hc2 hc0 hc8 hc3 h hz

  · by_contra h; exact reject_a139 z hc2 hc0 hc8 hc3 h hz

  · by_contra h; exact reject_a140 z hc2 hc0 hc8 hc3 h hz

  · by_contra h; exact reject_a136 z hc2 hc0 hc8 hc3 h hz

  · exact False.elim (h1 rfl)

  · by_contra h; exact reject_a138 z hc2 hc0 hc8 hc3 h hz

#print axioms pin_vs00

end
end MultiplicationBudget.BReflection.Ninth

