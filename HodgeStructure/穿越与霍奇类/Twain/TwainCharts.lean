import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace Twain

variable {F : Type*} [Field F]

theorem six (u z w f : F) (h : z^2 = u^3 + 1) (e : w^6 = f) :
    (z*w^3)^2 = (u*w^2)^3 + f := by
  rw [mul_pow,h,←e]
  ring

theorem four (u z w f : F) (h : z^2 = u^3 + u) (e : w^4 = f) :
    (z*w^3)^2 = (u*w^2)^3 + f*(u*w^2) := by
  rw [mul_pow,h,←e]
  ring

theorem both (u z a b f g : F)
    (h6 : z^2 = u^3+1) (s : a^6 = f) (t : b^6 = g) :
    (z*(a*b)^3)^2 = (u*(a*b)^2)^3 + f*g :=
  six _ _ _ _ h6 (by rw [mul_pow,s,t])

theorem pair (u z a b f g : F)
    (h4 : z^2 = u^3+u) (s : a^4 = f) (t : b^4 = g) :
    (z*(a*b)^3)^2 = (u*(a*b)^2)^3 + f*g*(u*(a*b)^2) :=
  four _ _ _ _ h4 (by rw [mul_pow,s,t])

theorem inv (u z a b c : F) (e : c ≠ 0) :
    (u/c^2)*(c*a*b)^2 = u*(a*b)^2 ∧
    (z/c^3)*(c*a*b)^3 = z*(a*b)^3 := by
  constructor <;> rw [mul_assoc c, mul_pow c,←mul_assoc,div_mul_cancel₀ _ (by exact pow_ne_zero _ e)]

end Twain
