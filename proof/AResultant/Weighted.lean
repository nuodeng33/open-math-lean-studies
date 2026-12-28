module

public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Algebra.Ring.Divisibility.Lemmas

/-! A-QUADRIC-INFINITY §2. Weighted bounds on determinants of any size. -/
@[expose] public section
namespace MultiplicationBudget.AResultant
open Polynomial Matrix
noncomputable section

variable {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]

theorem weighted_degree (A : Matrix n n R[X]) (r s : n → ℕ) {d : ℕ}
    (hs : ∑ j, s j ≤ d + ∑ i, r i)
    (ha : ∀ i j, A i j ≠ 0 → (A i j).natDegree + r i ≤ s j) :
    A.det.natDegree ≤ d := by
  rw [Matrix.det_apply]
  apply natDegree_sum_le_of_forall_le
  intro σ _
  apply (natDegree_smul_le _ _).trans
  by_cases hz : ∏ j, A (σ j) j = 0
  · simp [hz]
  refine le_trans (natDegree_prod_le _ _) ?_
  have hb := Finset.sum_le_sum (s := Finset.univ) (fun j hj =>
    ha (σ j) j (fun hu => hz (Finset.prod_eq_zero hj hu)))
  rw [Finset.sum_add_distrib,Equiv.sum_comp σ r] at hb
  exact Nat.le_of_add_le_add_right (hb.trans hs)

theorem weighted_factor [IsDomain R] (A : Matrix n n R) (c : R) (hc : c ≠ 0)
    (r s : n → ℕ) {d : ℕ} (hr : ∑ i, r i = d + ∑ j, s j)
    (ha : ∀ i j, c ^ r i ∣ A i j * c ^ s j) :
    c ^ d ∣ A.det := by
  rw [Matrix.det_apply]
  apply Finset.dvd_sum
  intro σ _
  apply dvd_smul_of_dvd
  have hb := Finset.prod_dvd_prod_of_dvd (s := Finset.univ)
    (fun j => c ^ r (σ j)) (fun j => A (σ j) j * c ^ s j) (fun j _ => ha (σ j) j)
  rw [Finset.prod_pow_eq_pow_sum,Equiv.sum_comp σ r,hr,pow_add,
    Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum] at hb
  exact (mul_dvd_mul_iff_right (pow_ne_zero _ hc)).mp hb

end
end MultiplicationBudget.AResultant
