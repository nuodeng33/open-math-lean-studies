import ConeActionFilter
import Mathlib.Algebra.MvPolynomial.Eval

namespace ConeAction

open MvPolynomial

variable {R I K : Type*} [CommRing R] [CommRing K] {v : AddValuation R (WithTop ℝ)}
    {a : ℝ} {x : R} {t : ℝ}

theorem pow_lower (h : lower v a x) (n : ℕ) :
    lower v ((n : ℝ) * a) (x ^ n) := by
  induction n with
  | zero => simpa using (unit_bound (v := v))
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact mult ih h

noncomputable def mass (A : I → ℝ) (d : I →₀ ℕ) :=
  ∑ i ∈ d.support, (d i : ℝ) * A i

theorem product_lower {A : I → ℝ} {b : I → R} (h : ∀ i, lower v (-(t * A i)) (b i))
    (d : I →₀ ℕ) (s : Finset I) :
    lower v (-(t * (∑ i ∈ s, (d i : ℝ) * A i))) (∏ i ∈ s, b i ^ d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (unit_bound (v := v))
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    refine weaken (mult (pow_lower (h i) (d i)) ih) ?_
    linarith only

theorem poly_lower {A : I → ℝ} {b : I → R} {f : K →+* R} {M : ℝ}
    (hf : ∀ k, lower v 0 (f k)) (hb : ∀ i, lower v (-(t * A i)) (b i))
    (ht : 0 ≤ t) (Q : MvPolynomial I K) (hq : ∀ d ∈ Q.support, mass A d ≤ M) :
    lower v (-(t * M)) ((eval₂Hom f b) Q) := by
  change lower v _ (eval₂ f b Q)
  rw [eval₂_eq]
  apply sum_bound
  intro d hd
  refine weaken (mult (hf _) (product_lower hb d d.support)) ?_
  rw [zero_add, neg_le_neg_iff]
  exact mul_le_mul_of_nonneg_left (hq d hd) ht

end ConeAction
