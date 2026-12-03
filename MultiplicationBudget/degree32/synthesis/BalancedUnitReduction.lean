import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Tactic

namespace MF25.BalancedUnitReduction
set_option exponentiation.threshold 5000
set_option maxRecDepth 8192

private instance : Fact (Nat.Prime 8101) := ⟨by norm_num⟩

/-- The constant conic at a vanishing half-difference cannot acquire
this missing angle in an odd-degree residue field over F_8101. -/
theorem nonsquare_angular_constant : ¬ IsSquare (1329 : ZMod 8101) := by
  intro h
  have he := (ZMod.euler_criterion (p:=8101) (a:=(1329:ZMod 8101)) (by decide)).mp h
  have hv := congrArg ZMod.val he
  change (((1329 : ℕ) : ZMod 8101)^4050).val = (1 : ZMod 8101).val at hv
  rw [← Nat.cast_pow, ZMod.val_natCast, ZMod.val_one_eq_one_mod] at hv
  have hm : Nat.pow 1329 4050 % 8101 = 8100 := by decide
  omega

theorem ratio_constant : (2277 : ZMod 8101) = 20*1329 := by decide

/-- When a low direction is quartic-only, proportionality of the three
projected rows and the vanished high pivot give h = 2KL. In the normalized
unit-pair slice this would identify 10 AB and 32 AB. -/
theorem no_second_quartic {K : Type*} [Field K] (A B : K)
    (hA : A ≠ 0) (hB : B ≠ 0) (hp : (22:K) ≠ 0)
    (h : 10*A*B = 2*(-4*A)*(-4*B)) : False := by
  have z : (22:K)*A*B=0 := by linear_combination -h
  exact (mul_ne_zero (mul_ne_zero hp hA) hB) z

#print axioms nonsquare_angular_constant
#print axioms ratio_constant
#print axioms no_second_quartic
end MF25.BalancedUnitReduction
