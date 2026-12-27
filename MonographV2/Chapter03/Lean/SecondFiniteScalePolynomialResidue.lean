import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Coeff

namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial

/-- The exact leading coefficient of an integral scale polynomial survives
residue after removing its proven power of the actual scale. This is the
formal-polynomial analogue of the sparse normalized factor lemma, avoiding
expansion of the original monic-division rows. -/
theorem secondFinite_scalePolynomial_leading_residue
    {D E:Type*} [CommRing D] [IsDomain D] [CommRing E]
    (ρ:D→+*E) (a:D) (ha:a≠0) (hρ:ρ a=0) (p:D[X]) (d:ℕ)
    (hp:(X^d:D[X])∣p) (he:p.eval a=0):ρ (p.coeff d)=0:=by
  obtain ⟨q,hq⟩:=hp
  rw [hq,eval_mul,eval_pow,eval_X] at he
  have hqe:q.eval a=0:=(mul_eq_zero.mp he).resolve_left (pow_ne_zero _ ha)
  have hQ:(q.map ρ).eval (ρ a)=0:=by rw [eval_map_apply,hqe,map_zero]
  rw [hρ,←coeff_zero_eq_eval_zero,coeff_map] at hQ
  rw [hq]
  have H: (X^d*q).coeff d=q.coeff 0:=by
    simpa only [Nat.zero_add] using coeff_X_pow_mul q d 0
  rw [H]
  exact hQ

/-- A valuation-polynomial leading residue with possible extra source slots
needs only the vanishing coefficients below the desired direction degree,
not a factored expanded representation. -/
theorem secondFinite_scalePolynomial_filtered_residue
    {D E:Type*} [CommRing D] [IsDomain D] [CommRing E]
    (ρ:D→+*E) (a:D) (ha:a≠0) (hρ:ρ a=0) (p:D[X]) (d:ℕ)
    (hp:∀ j<d,p.coeff j=0) (he:p.eval a=0):ρ (p.coeff d)=0:=
  secondFinite_scalePolynomial_leading_residue ρ a ha hρ p d (X_pow_dvd_iff.mpr hp) he

#print axioms secondFinite_scalePolynomial_leading_residue
#print axioms secondFinite_scalePolynomial_filtered_residue
end MultiplicationBudget.BReflection.Semilinear
