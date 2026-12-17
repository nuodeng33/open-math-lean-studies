module

public import RhoData
public import RhoFast

@[expose] public section

namespace IE28.Rho.Data

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem checkv9 : ∀ i l : Fin 11, rightFast (matA g) (v 9) i l = v 10 i l := by
  intro i
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem checkw9 : ∀ i l : Fin 11, leftFast (matA g) (w 9) i l = w 10 i l := by
  intro i
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem checkv10 : ∀ i l : Fin 11, rightFast (matA g) (v 10) i l = v 11 i l := by
  intro i
  fin_cases i <;> decide +kernel

end IE28.Rho.Data
