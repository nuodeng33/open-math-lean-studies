module

public import RhoData
public import RhoFast

@[expose] public section

namespace IE28.Rho.Data

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem checkv6 : ∀ i l : Fin 11, rightFast (matA g) (v 6) i l = v 7 i l := by
  intro i
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem checkw6 : ∀ i l : Fin 11, leftFast (matA g) (w 6) i l = w 7 i l := by
  intro i
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem checkv7 : ∀ i l : Fin 11, rightFast (matA g) (v 7) i l = v 8 i l := by
  intro i
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem checkw7 : ∀ i l : Fin 11, leftFast (matA g) (w 7) i l = w 8 i l := by
  intro i
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem checkv8 : ∀ i l : Fin 11, rightFast (matA g) (v 8) i l = v 9 i l := by
  intro i
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem checkw8 : ∀ i l : Fin 11, leftFast (matA g) (w 8) i l = w 9 i l := by
  intro i
  fin_cases i <;> decide +kernel

end IE28.Rho.Data
