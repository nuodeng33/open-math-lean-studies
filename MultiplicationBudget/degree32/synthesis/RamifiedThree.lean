import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! Algebra at the two toric centres used to bound the degree of the
characteristic-zero residual stratum. The general support lists, directional
derivatives and the mixed-volume computation are external certificates. -/
namespace MF25.RamifiedThree
open Polynomial

/-- The remaining affine algebra after the three angular pivots and
the uniformizer have been eliminated. -/
theorem double_centre_length {K : Type*} [Field K] (l : K) (hl : l≠0) :
    Module.finrank K (K[X] ⧸ Ideal.span {C l * X^2}) = 2 := by
  rw [finrank_quotient_span_eq_natDegree, natDegree_C_mul hl]
  simp

/-- The last two triangular angular equations in the codimension-two chart. -/
theorem angular_unique {K : Type*} [Field K]
    (a b c d e V T V' T' : K) (hb : b≠0) (hd : d≠0) (hT : T≠0)
    (h₁ : a+b*(V*T)=0) (h₂ : c+d*T+e*(V*T)=0)
    (g₁ : a+b*(V'*T')=0) (g₂ : c+d*T'+e*(V'*T')=0) :
    V=V' ∧ T=T' := by
  have hp : V*T=V'*T' := by
    apply mul_left_cancel₀ hb
    linear_combination h₁-g₁
  have ht : T=T' := by
    apply mul_left_cancel₀ hd
    linear_combination h₂-g₂-e*hp
  exact ⟨mul_right_cancel₀ hT (hp.trans (by rw [ht])),ht⟩

/-- First three rows have a triangular pivot block and zero last two
columns. This is its determinant times the remaining two-by-two minor. -/
theorem transverse_modular_product :
    (590*966*857*(868*186-231*845) : ZMod 1009) = 470 ∧
    (470 : ZMod 1009) ≠ 0 := by decide +kernel

/-- Cancellation that keeps the residual surface equation linear in the
new parameter b=c4−(2/3)v after clearing constant factors. -/
theorem shift_identity {K : Type*} [CommRing K] (a l A chi k : K) :
    3*a*(l*(2*k-A)-(2*k*l-chi))+4*l+6*a*k*l =
      3*a*(chi-A*l+2*k*l)+4*l := by ring

#print axioms double_centre_length
#print axioms angular_unique
#print axioms transverse_modular_product
#print axioms shift_identity
end MF25.RamifiedThree
