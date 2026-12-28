import Mathlib.Algebra.Polynomial.Taylor
import StructureCompetition.PrefixFamilies.Parameters
namespace StructureCompetition.PrefixFamilies
open Polynomial
open scoped Polynomial
noncomputable section
lemma affine_scale_coeff (p : ℝ[X]) (a : ℝ) (k : ℕ) :
    (p.comp (C a * X)).coeff k = a^k * p.coeff k := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [add_comp, coeff_add, hp, hq, coeff_add, mul_add]
  | monomial i r =>
    rw [monomial_comp, mul_pow, ← map_pow, ← mul_assoc, ← map_mul, coeff_C_mul, coeff_X_pow, coeff_monomial]
    by_cases h : k=i
    · subst k; simp; ring
    · simp [h]
lemma translated_row_six (p : ℝ[X]) (h : p.natDegree ≤ 6) (a : ℝ) (k : ℕ) :
    (taylor a p).coeff k = ∑ j ∈ Finset.range (6-k+1), ((j+k).choose k : ℝ)*p.coeff (j+k)*a^j := by
  have hd : (hasseDeriv k p).natDegree < 6-k+1 := by
    have := natDegree_hasseDeriv_le p k
    omega
  simp only [taylor_coeff,eval_eq_sum_range' hd,hasseDeriv_coeff]
lemma affine_row (p : ℝ[X]) (h : p.natDegree ≤ 6) (a b : ℝ) (k : ℕ) :
    (p.comp (C a*X+C b)).coeff k =
      a^k * ∑ j ∈ Finset.range (6-k+1), ((j+k).choose k : ℝ)*p.coeff (j+k)*b^j := by
  rw [← show (X+C b).comp (C a*X) = C a*X+C b by simp [add_comp],
    ← comp_assoc, ← taylor_apply, affine_scale_coeff, translated_row_six p h]
def depressedA (θ : Parameters) : ℝ := θ.v+5*θ.u^2/8
def depressedB (θ : Parameters) : ℝ := θ.w+3*θ.u*θ.v/2+5*θ.u^3/8
def transformed (θ : Parameters) (a q : ℝ) : Parameters :=
  ⟨-4*q, a^2*depressedA θ-10*q^2,
    a^3*depressedB θ+6*a^2*depressedA θ*q-20*q^3⟩
theorem affine_missing (θ : Parameters) (p : ℝ[X]) (h : p.natDegree ≤ 6)
    (a q : ℝ) :
    missing θ (p.comp (C a*X+C (q+a*θ.u/4))) = a^3*missing (transformed θ a q) p := by
  change (p.comp (C a*X+C (q+a*θ.u/4))).coeff 3 -
    θ.u*(p.comp (C a*X+C (q+a*θ.u/4))).coeff 4 -
    θ.v*(p.comp (C a*X+C (q+a*θ.u/4))).coeff 5 -
    θ.w*(p.comp (C a*X+C (q+a*θ.u/4))).coeff 6 =
    a^3*(p.coeff 3-(transformed θ a q).u*p.coeff 4-
      (transformed θ a q).v*p.coeff 5-(transformed θ a q).w*p.coeff 6)
  simp only [affine_row p h, transformed, depressedA, depressedB]
  norm_num [Finset.sum_range_succ, Nat.choose]
  ring
#print axioms affine_missing
end
end StructureCompetition.PrefixFamilies
