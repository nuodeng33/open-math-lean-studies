import FiberTrace
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

noncomputable section
namespace TraceLimit

variable {A : Type*} [Ring A] {a c s t : A}

theorem antiPair (ha : a*a = 0) (hac : a*c = -(c*a)) : (a*c)*(a*c) = 0 := by
  have hc : c*a = -(a*c) := by rw [hac,neg_neg]
  rw [mul_assoc,← mul_assoc c a c,hc,neg_mul,mul_neg,← mul_assoc,←mul_assoc,ha,
    zero_mul,zero_mul,neg_zero]

theorem plusOdd (ha : a*a = 0) (hs : s*s = 0) (has : a*s = -(s*a)) :
    (a+s)*(a+s) = 0 := by
  rw [add_mul,mul_add,mul_add,ha,hs,has]
  abel

theorem mixedOdd (hac : a*c = -(c*a)) (htc : a*t = -(t*a))
    (hsc : s*c = -(c*s)) (hst : s*t = -(t*s)) :
    (a+s)*(c+t) = -((c+t)*(a+s)) := by
  simp only [add_mul,mul_add,hac,htc,hsc,hst]
  abel

theorem oddSquare (ha : a*a = 0) (hs : s*s = 0) (has : a*s = -(s*a))
    (hac : a*c = -(c*a)) (htc : a*t = -(t*a)) (hsc : s*c = -(c*s)) (hst : s*t = -(t*s)) :
    ((a+s)*(c+t))*((a+s)*(c+t)) = 0 :=
  antiPair (plusOdd ha hs has) (mixedOdd hac htc hsc hst)

variable {B : Type*} [CommRing B] {e z : B} {r : ℕ}

theorem oddTrace (τ : A →+ B) (hat : τ (a*t) = 0)
    (hsc : τ (s*c) = 0) (hst : τ (s*t) = r*e) :
    τ ((a+s)*(c+t)) = τ (a*c) + r*e := by
  simp only [add_mul,mul_add,map_add,hat,hsc,hst,add_zero,zero_add]

theorem markedPow (he : e*e = 0) (z : B) (n : ℕ) :
    (z+e)^(n+1) = z^(n+1) + (n+1:B) * z^n * e := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ (z+e),ih]
    push_cast
    rw [pow_succ z (n+1),pow_succ z n]
    linear_combination ((n+1:B)*z^n) * he

end TraceLimit
