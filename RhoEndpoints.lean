module

public import RhoData
public import RhoFast

@[expose] public section

namespace IE28.Rho.Data

theorem g_zero : g 0 = one := by
  funext i
  have H : ∀ i : Fin 11, g 0 i = one i := by decide +kernel
  exact H i

theorem v_zero : v 0 = Pi.single (Fin.last 10) one := by
  funext i l
  have H : ∀ i l : Fin 11, v 0 i l = (Pi.single (Fin.last 10) one : Fin 11 → C) i l := by decide +kernel
  exact H i l

theorem w_zero : w 0 = Pi.single 0 one := by
  funext i l
  have H : ∀ i l : Fin 11, w 0 i l = (Pi.single 0 one : Fin 11 → C) i l := by decide +kernel
  exact H i l

theorem v_terminal : v 11 = 0 := by
  funext i l
  have H : ∀ i l : Fin 11, v 11 i l = 0 := by decide +kernel
  exact H i l

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem checked_dv : rightStep (matD g) (v 10) = dv := by
  funext i l
  rw [← rightFast_eq]
  have H : ∀ i l : Fin 11, rightFast (matD g) (v 10) i l = dv i l := by decide +kernel
  exact H i l

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem checked_pair : pair (w 10) dv = smul (Nat.factorial 10 : ℚ) T := by
  funext i
  rw [← pairFast_eq]
  have H : ∀ i : Fin 11, pairFast (w 10) dv i = smul (Nat.factorial 10 : ℚ) T i := by decide +kernel
  exact H i

#print axioms IE28.Rho.Data.checked_dv
#print axioms IE28.Rho.Data.checked_pair

end IE28.Rho.Data
