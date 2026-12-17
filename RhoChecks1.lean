module

public import RhoData
public import RhoFast

@[expose] public section

namespace IE28.Rho.Data

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem checkv3 : ∀ i l : Fin 11, rightFast (matA g) (v 3) i l = v 4 i l := by
  intro i
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem checkw3 : ∀ i l : Fin 11, leftFast (matA g) (w 3) i l = w 4 i l := by
  intro i
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem checkv4 : ∀ i l : Fin 11, rightFast (matA g) (v 4) i l = v 5 i l := by
  intro i
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem checkw4 : ∀ i l : Fin 11, leftFast (matA g) (w 4) i l = w 5 i l := by
  intro i
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem checkv5 : ∀ i l : Fin 11, rightFast (matA g) (v 5) i l = v 6 i l := by
  intro i
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem checkw5 : ∀ i l : Fin 11, leftFast (matA g) (w 5) i l = w 6 i l := by
  intro i
  fin_cases i <;> decide +kernel

end IE28.Rho.Data
