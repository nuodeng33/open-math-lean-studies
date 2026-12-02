import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace MF25.QuarticWindowParity
variable {K : Type*} [Field K] [CharZero K]

/-- The covector annihilates the second coefficient in the tangent direction. -/
theorem tangent_cancellation (p : K) :
    418*p^2+(1356*p^2)/3-3*(290*p^2)=0 := by ring

/-- Pull the native third-order constraint back to the surviving prefix labels. -/
theorem circuit_pullback (P Q U V F : K) (hU : U ≠ 0) (hF : F*U=V) :
    let A := 2*P+5*U/12
    let B := 2*Q+5*V/12
    let k := P-5*U/8
    let l := Q-5*V/8
    let H := (P*V+Q*U+3*U*V/4)/U
    2*(15*A*F+5*B+90*(A+k)*F+10*(B+l)+132*F^3-35*F*(8*P)-20*H-8*Q)
      =24*Q-55*V+264*F^3 := by
  have head : (P*V+Q*U+3*U*V/4)/U = P*F+Q+3*V/4 := by
    apply (div_eq_iff hU).2
    linear_combination -P*hF
  dsimp
  rw [head]
  linear_combination (-25:K)*hF

/-- A nonzero quadratic residue product and the surviving odd row give
    the sextic polynomial over the original frozen field. -/
theorem sextic_constraint (Y W F U V : K)
    (hf : F*U=V) (hp : U*V= -24*W/29)
    (hr : 3*Y-55*V+264*F^3=0) :
    (264*F^3+3*Y)^2+(72600/29)*W*F=0 := by
  have hv : 264*F^3+3*Y=55*V := by linear_combination hr
  rw [hv]
  linear_combination -3025*V*hf+3025*F*hp

/-- The same native perturbation after the constant slot survives and
    the original triangular t-pivot vanishes to higher order. -/
theorem vanishing_pivot_pullback (P Q U V F : K) (hU : U ≠ 0) (hF : F*U=V) :
    let A := 2*P+U/4
    let B := 2*Q+V/4
    let k := P-3*U/8
    let l := Q-3*V/8
    let H := (P*V+Q*U+5*U*V/4)/U
    2*(15*A*F+5*B+90*(A+k)*F+10*(B+l)+132*F^3-35*F*(8*P)-20*H-8*Q)
      =24*Q-65*V+264*F^3 := by
  have head : (P*V+Q*U+5*U*V/4)/U = P*F+Q+5*V/4 := by
    apply (div_eq_iff hU).2
    linear_combination -P*hF
  dsimp
  rw [head]
  linear_combination (-15:K)*hF

theorem vanishing_pivot_sextic (Y W F U V : K)
    (hf : F*U=V) (hp : U*V=8*W/17)
    (hr : 3*Y-65*V+264*F^3=0) :
    (264*F^3+3*Y)^2-(33800/17)*W*F=0 := by
  have hv : 264*F^3+3*Y=65*V := by linear_combination hr
  rw [hv]
  linear_combination -4225*V*hf+4225*F*hp

#print axioms tangent_cancellation
#print axioms circuit_pullback
#print axioms sextic_constraint
#print axioms vanishing_pivot_pullback
#print axioms vanishing_pivot_sextic
end MF25.QuarticWindowParity
