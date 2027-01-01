import JetSquareSeed

namespace JetSquare

open Polynomial

noncomputable def change (l : ℕ) (p a : ℚ[X]) :=
  a - 2*p*C (a.coeff 0/2) - X^(l+1)*(C (a.coeff 0/2))^2

theorem drop (l : ℕ) {p : ℚ[X]} (a : ℚ[X]) (h : p.coeff 0 = 1) :
    X ∣ change l p a := by
  rw [X_dvd_iff,change,coeff_sub,coeff_sub, X_dvd_iff.mp (dvd_mul_of_dvd_left
    (dvd_pow_self X (Nat.succ_ne_zero l)) ((C (a.coeff 0/2))^2))]
  change constantCoeff (a - 2*p*C (a.coeff 0/2)) - 0 = 0
  rw [map_sub,map_mul,map_mul,map_ofNat,constantCoeff_apply,constantCoeff_apply,
    constantCoeff_apply,coeff_C_zero,h]
  ring

theorem factor (l : ℕ) (p a : ℚ[X]) (h : 1+X-p^2=X^(l+1)*a) :
    1+X-(step l p a)^2 = X^(l+1)*change l p a := by
  unfold step change
  rw [show (1+X : ℚ[X]) = X^(l+1)*a + p^2 from sub_eq_iff_eq_add.mp h]
  ring

end JetSquare
