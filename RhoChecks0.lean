module

public import RhoData
public import RhoFast

@[expose] public section

namespace IE28.Rho.Data

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem checkv0 : ∀ i l : Fin 11, rightFast (matA g) (v 0) i l = v 1 i l := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem checkw0 : ∀ i l : Fin 11, leftFast (matA g) (w 0) i l = w 1 i l := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem checkv1 : ∀ i l : Fin 11, rightFast (matA g) (v 1) i l = v 2 i l := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem checkw1 : ∀ i l : Fin 11, leftFast (matA g) (w 1) i l = w 2 i l := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem checkv2 : ∀ i l : Fin 11, rightFast (matA g) (v 2) i l = v 3 i l := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem checkw2 : ∀ i l : Fin 11, leftFast (matA g) (w 2) i l = w 3 i l := by
  decide +kernel

end IE28.Rho.Data
