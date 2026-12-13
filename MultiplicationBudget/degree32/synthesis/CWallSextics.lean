import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

namespace MF25.CWallSextics

variable {K : Type*} [Field K]

/-- Elimination and recovery on the chart p ≠ 0. -/
theorem eliminate_c {p j J c R T : K} (hp : p ≠ 0) (hj : j = J - c*p) :
    j = 0 ∧ R - c*T = 0 ↔ c = J/p ∧ p*R - T*J = 0 := by
  rw [eq_div_iff hp]
  constructor
  · rintro ⟨hz, hr⟩
    have hc : c*p = J := by linear_combination hj - hz
    exact ⟨hc, by linear_combination p*hr + T*hc⟩
  · rintro ⟨hc, hr⟩
    refine ⟨by linear_combination hj - hc, ?_⟩
    apply mul_left_cancel₀ hp
    linear_combination hr - T*hc

variable [CharZero K]

/-- Either coordinate determines r. The reciprocal formula is defined
because the second coordinate differs from V. -/
theorem recover_r {r θ u v U V : K} (hr : r ≠ 0) (ht : θ ≠ 0)
    (hu : u = U - 2*r/3) (hv : v = V - 2*(θ/r)/3) :
    r = 3*(U-u)/2 ∧ V-v ≠ 0 ∧ r = 2*θ/(3*(V-v)) := by
  have hd : V-v ≠ 0 := by
    rw [hv, sub_sub_cancel]
    exact div_ne_zero (mul_ne_zero (by norm_num) (div_ne_zero ht hr)) (by norm_num)
  refine ⟨by linear_combination 3*hu/2, hd, ?_⟩
  apply (eq_div_iff (mul_ne_zero (by norm_num) hd)).mpr
  rw [hv, sub_sub_cancel]
  field_simp

theorem recover_B {χ A B Y T J : K} (hc : χ = A*B/2)
    (he : χ = (5*A*B - A*Y - B*T)/2 + J) (hd : T-4*A ≠ 0) :
    B = (2*J - A*Y)/(T - 4*A) := by
  apply (eq_div_iff hd).mpr
  linear_combination 2*he - 2*hc

#print axioms eliminate_c
#print axioms recover_r
#print axioms recover_B

end MF25.CWallSextics
