import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.Ring

namespace Period
variable {p : ℕ} [hp : Fact p.Prime]
variable {a j : ℕ} {q z k n : ℤ}

theorem power_value (p : ℕ) [h : Fact p.Prime] (i : ℕ) :
    padicValInt p ((p:ℤ)^i) = i := by
  induction i with
  | zero => simp
  | succ i hi =>
    rw [pow_succ,padicValInt_mul_eq_succ (p:=p) _ (pow_ne_zero _ (Int.natCast_ne_zero.mpr h.out.ne_zero)),hi]

theorem value_le (h : (p:ℤ)^a ∣ z) (hz : z≠0) :
    a ≤ padicValInt p z := ((padicValInt_dvd_iff (p:=p) _ _).mp h).resolve_left hz

theorem factor (h : a ≤ padicValInt p z) : (p:ℤ)^a ∣ z :=
  (padicValInt_dvd_iff (p:=p) _ _).mpr (Or.inr h)

theorem product_value (hq : q≠0) (hz : z≠0) :
    padicValInt p (q*z^2)=padicValInt p q+2*padicValInt p z := by
  rw [pow_two,padicValInt.mul hq (mul_ne_zero hz hz),padicValInt.mul hz hz]
  omega

end Period
