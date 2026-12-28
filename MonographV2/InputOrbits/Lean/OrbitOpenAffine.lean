import OrbitOpenCover
import Mathlib.Algebra.Polynomial.Derivative

/-! Substitution by a polynomial which equals X at the center. -/
namespace MF25.FullOrbit.Jet
open Polynomial Filter Topology
open scoped Polynomial
noncomputable section
set_option maxHeartbeats 1800000
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f df g dg : E → ℝ[X]}

theorem fixed_comp (hg : Jet g dg) (hz : g 0 = X) (p : ℝ[X]) :
    Jet (fun x => p.comp (g x)) (fun v => derivative p * dg v) := by
  induction p using Polynomial.induction_on with
  | C a => simpa only [C_comp,derivative_C,zero_mul] using (const (E:=E) (C a))
  | add a b ha hb => simpa only [add_comp,derivative_add,add_mul] using ha.add hb
  | monomial n a ih =>
    rw [pow_succ,← mul_assoc]
    have h := ih.mul hg
    simp only [hz,comp_X] at h
    simp only [mul_comp,X_comp,derivative_mul,derivative_X,mul_one,add_mul] at h ⊢
    convert h using 1
    funext v
    ring

theorem coeff_jet (hf : Jet f df) (k : ℕ) :
    Jet (fun x => C ((f x).coeff k)) (fun v => C ((df v).coeff k)) where
  smooth j := by
    by_cases hj : j=0
    · subst j; simp only [coeff_C_zero]; exact hf.smooth k
    simp only [coeff_C,hj,ite_false]
    exact analyticAt_const
  slope v j := by
    by_cases hj : j=0
    · subst j; simp only [coeff_C_zero]; exact hf.slope v k
    simp only [coeff_C,hj,ite_false]
    exact hasDerivAt_const _ _

theorem affine {n : ℕ} (a b : Fin n) :
    Jet (fun x : Fin n → ℝ => C (1+x a)*X + C (x b))
      (fun v => C (v a)*X + C (v b)) := by
  have h := (((const 1).add (coord a)).mul (const X)).add (coord b)
  simpa only [map_add,map_one,zero_add,mul_zero,add_zero] using h

theorem shift {n : ℕ} (b : Fin n) :
    Jet (fun x : Fin n → ℝ => X + C (x b)) (fun v => C (v b)) := by
  simpa only [zero_add] using (const X).add (coord b)

theorem comp {r : ℕ} (hf : Jet f df) (hg : Jet g dg) (hz : g 0 = X)
    (hd : ∀ x, (f x).natDegree ≤ r) :
    Jet (fun x => (f x).comp (g x)) (fun v => df v + derivative (f 0) * dg v) := by
  have h := sum (E:=E) (Finset.range (r+1))
    (fun k x => C ((f x).coeff k) * ((X^k : ℝ[X]).comp (g x)))
    (fun k v => C ((df v).coeff k) * ((X^k : ℝ[X]).comp (g 0)) +
      C ((f 0).coeff k) * (derivative (X^k : ℝ[X]) * dg v))
    (fun k _ => (hf.coeff_jet k).mul (hg.fixed_comp hz (X^k)))
  have fd (v : E) : (df v).natDegree ≤ r :=
    natDegree_le_iff_coeff_eq_zero.mpr (fun _ hk => hf.above hd v hk)
  convert h using 1
  · funext x
    conv_lhs => rw [(f x).as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le (hd x))]
    simp only [Polynomial.sum_comp,mul_comp,C_comp]
  · funext v
    conv_lhs => rw [(df v).as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le (fd v)),
      (f 0).as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le (hd 0))]
    simp only [hz,comp_X,Finset.sum_add_distrib,derivative_sum,derivative_C_mul,
      Finset.sum_mul,mul_assoc]

#print axioms comp
#print axioms affine
end
end MF25.FullOrbit.Jet
