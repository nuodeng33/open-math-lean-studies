import Mathlib.Tactic

/-! Exact two ordered divisions and their odd differential at the putative
physical limit of the (10,16) chart. Each displayed remainder is below 12.
The geometric and valuation arguments are in high-product-cutoff.md. -/
namespace MF25.UpperProductPole

section
variable {K : Type*} [Field K] [CharZero K]

theorem divisions_and_odd_differential (x v : K) :
    let D := x^12-x^10/2+x^8/16+x^6/16-9*x^4/128+13*x^2/256
    let Q := x^20+x^18/2+3*x^16/16+7*x^12/256-7*x^10/512-85*x^8/4096
      -85*x^6/4096-413*x^4/65536-381*x^2/131072-553/1048576
    let R := -49*x^10/524288+13847*x^8/16777216+2493*x^6/16777216
      +14835*x^4/134217728+7189*x^2/268435456
    let pi := x^8+x^6+5*x^4/8+3*x^2/16+23/256
    let r := -23*x^8/512-23*x^6/512-623*x^4/65536-979*x^2/131072-553/1048576
    let dD := x^9/2-x^3/32+v*x
    let dQ := x^17/2-x^13/8-x^11/16+x^9*(7/512-v)+x^7*(3/512-v)
      +x^5*(31/4096-5*v/8)+x^3*(129/8192-3*v/16)+x*(1821/131072-23*v/256)
    let dR := 197*x^11/32768+x^9*(23*v/512-525/262144)
      +x^7*(23*v/512-359/1048576)+x^5*(623*v/65536+1449/16777216)
      +x^3*(979*v/131072-12113/16777216)+553*v*x/1048576
    let dpi := -x^3/2-11*x/16
    let dr := -7*x^11/16+x^9*(19/256-2*v)+x^7*(17/512-2*v)
      +x^5*(-5*v/4-39/4096)+x^3*(219/4096-3*v/8)+x*(1821/131072-23*v/128)
    x^32=D*Q+R ∧ Q=D*pi+r ∧ x^29-Q*dD=D*dQ+dR ∧ dQ-pi*dD=D*dpi+dr := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

end
#print axioms divisions_and_odd_differential
end MF25.UpperProductPole
