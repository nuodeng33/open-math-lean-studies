module

public import TensorFrontiers.TR19.Effective.Cost
public import Mathlib.Data.Finset.NatAntidiagonal

/-!
# Arithmetic size bounds for isolating one indeterminate

A product of two polynomials of degree at most k has no nonzero coefficient
past 2k. In the remaining range, its coefficient formula has at most
2k + 1 terms. The same recurrence bounds integer coefficients on an axis
and expression costs when the other indeterminates are retained.
-/

@[expose] public section
set_option autoImplicit false

open TensorFrontiers.Exact Polynomial
open scoped Polynomial

namespace TensorFrontiers.TR19.Effective

/-- The first entry bounds the cost of lifting a product, and the second
bounds the size of integer coefficients of a product. -/
def productBound (k : ℕ) : ℕ := max (3 * k + 2) ((2 * k + 1) * (k * k))

/-- Size bound for a polynomial of expression cost n after the split. -/
def splitBound : ℕ → ℕ
  | 0 => 1
  | n + 1 => productBound (splitBound n)

namespace Split

variable {ι : Type} {k : ℕ}

theorem product_linear (k : ℕ) : 3 * k + 2 ≤ productBound k := le_max_left _ _

theorem product_ge (k : ℕ) : k ≤ productBound k := by
  have := product_linear k
  omega

theorem split_succ (n : ℕ) : splitBound n + 1 ≤ splitBound (n + 1) := by
  rw [splitBound]
  have := product_linear (splitBound n)
  omega

theorem split_mono : Monotone splitBound :=
  monotone_nat_of_le_succ fun n => (Nat.le_succ _).trans (split_succ n)

theorem split_pos (n : ℕ) : 1 ≤ splitBound n := split_mono (Nat.zero_le n)

theorem lifted_C {p : ZPoly ι} (h : Cost k p) : Lifted k (C p) := by
  refine ⟨by simp, fun j => ?_⟩
  rw [coeff_C]
  split
  · exact h
  · exact Cost.zero

theorem lifted_X (h : 1 ≤ k) : Lifted k (X : (ZPoly ι)[X]) := by
  refine ⟨by simpa using h, fun j => ?_⟩
  rw [coeff_X]
  split
  · exact Cost.one h
  · exact Cost.zero

theorem lifted_add {p q : (ZPoly ι)[X]} (hp : Lifted k p) (hq : Lifted k q) :
    Lifted (productBound k) (p + q) := by
  have hl := product_linear k
  refine ⟨(natDegree_add_le_of_le hp.1 hq.1).trans (by omega), fun j => ?_⟩
  rw [coeff_add]
  exact ((hp.2 j).add (hq.2 j)).mono (by omega)

theorem lifted_sub {p q : (ZPoly ι)[X]} (hp : Lifted k p) (hq : Lifted k q) :
    Lifted (productBound k) (p - q) := by
  have hl := product_linear k
  refine ⟨(natDegree_sub_le_of_le hp.1 hq.1).trans (by omega), fun j => ?_⟩
  rw [coeff_sub]
  exact ((hp.2 j).sub (hq.2 j)).mono (by omega)

theorem lifted_mul {p q : (ZPoly ι)[X]} (hp : Lifted k p) (hq : Lifted k q) :
    Lifted (productBound k) (p * q) := by
  have hd := natDegree_mul_le_of_le hp.1 hq.1
  have hl := product_linear k
  refine ⟨hd.trans (by omega), fun j => ?_⟩
  by_cases hj : j ≤ 2 * k
  · rw [coeff_mul]
    have hh : Cost (k + 1 + (Finset.antidiagonal j).card) ((p * q).coeff j) := by
      rw [coeff_mul]
      exact Cost.sum fun x _ => (hp.2 x.1).mul (hq.2 x.2)
    rw [coeff_mul, Finset.Nat.card_antidiagonal] at hh
    exact hh.mono (by omega)
  rw [coeff_eq_zero_of_natDegree_lt (by omega)]
  exact Cost.zero

theorem box_C {z : ℤ} (h : z.natAbs ≤ k) : Box k (C z) := by
  refine ⟨by simp, fun j => ?_⟩
  rw [coeff_C]
  split
  · exact h
  · simp

theorem box_X (h : 1 ≤ k) : Box k X := by
  refine ⟨by simpa using h, fun j => ?_⟩
  rw [coeff_X]
  split
  · simpa using h
  · simp

theorem box_add {p q : ℤ[X]} (hp : Box k p) (hq : Box k q) :
    Box (productBound k) (p + q) := by
  have hl := product_linear k
  refine ⟨(natDegree_add_le_of_le hp.1 hq.1).trans (by omega), fun j => ?_⟩
  rw [coeff_add]
  exact (Int.natAbs_add_le _ _).trans ((Nat.add_le_add (hp.2 j) (hq.2 j)).trans (by omega))

theorem box_sub {p q : ℤ[X]} (hp : Box k p) (hq : Box k q) :
    Box (productBound k) (p - q) := by
  have hl := product_linear k
  refine ⟨(natDegree_sub_le_of_le hp.1 hq.1).trans (by omega), fun j => ?_⟩
  rw [coeff_sub]
  exact (Int.natAbs_sub_le _ _).trans ((Nat.add_le_add (hp.2 j) (hq.2 j)).trans (by omega))

end Split

open Split

theorem split_ge (n : ℕ) : n ≤ splitBound n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih => exact (Nat.succ_le_succ ih).trans (split_succ n)

theorem box_mul {k : ℕ} {p q : ℤ[X]} (hp : Box k p) (hq : Box k q) :
    Box (productBound k) (p * q) := by
  have hd := natDegree_mul_le_of_le hp.1 hq.1
  have hl := product_linear k
  refine ⟨hd.trans (by omega), fun j => ?_⟩
  by_cases hj : j ≤ 2 * k
  · rw [coeff_mul]
    apply (Int.natAbs_sum_le _ _).trans
    calc
      _ ≤ ∑ _ ∈ Finset.antidiagonal j, k * k := Finset.sum_le_sum fun x _ => by
        rw [Int.natAbs_mul]
        exact Nat.mul_le_mul (hp.2 _) (hq.2 _)
      _ = (j + 1) * (k * k) := by simp
      _ ≤ (2 * k + 1) * (k * k) := Nat.mul_le_mul_right _ (Nat.succ_le_succ hj)
      _ ≤ productBound k := le_max_right _ _
  rw [coeff_eq_zero_of_natDegree_lt (by omega)]
  simp

theorem lift_bound {ι : Type} {k : ℕ} {p : ZPoly ι} (h : Cost k p) (i : ι) :
    Lifted (splitBound k) (Exact.isolate i p) := by
  induction h with
  | @scalar n z hz =>
    rw [map_intCast]
    simpa using lifted_C (Cost.scalar (ι := ι) z (hz.trans (split_ge n)))
  | @variableX n j =>
    by_cases hj : j = i
    · simpa [Exact.isolate, hj] using lifted_X (ι := ι) (split_pos n)
    · simpa [Exact.isolate, hj] using lifted_C (Cost.variableX (n := splitBound n) j)
  | add _ _ hp hq => rw [map_add]; exact lifted_add hp hq
  | sub _ _ hp hq => rw [map_sub]; exact lifted_sub hp hq
  | mul _ _ hp hq => rw [map_mul]; exact lifted_mul hp hq
  | mono _ hle ih => exact ih.mono (split_mono hle)

theorem axis_bound {ι : Type} {k : ℕ} {p : ZPoly ι} (h : Cost k p) (i : ι) :
    Box (splitBound k) (Exact.univariate i p) := by
  induction h with
  | @scalar n z hz =>
    rw [map_intCast]
    simpa using box_C (hz.trans (split_ge n))
  | @variableX n j =>
    by_cases hj : j = i
    · simpa [Exact.univariate, hj] using box_X (split_pos n)
    · simp [Exact.univariate, hj, Box]
  | add _ _ hp hq => rw [map_add]; exact box_add hp hq
  | sub _ _ hp hq => rw [map_sub]; exact box_sub hp hq
  | mul _ _ hp hq => rw [map_mul]; exact box_mul hp hq
  | mono _ hle ih => exact ih.mono (split_mono hle)

end TensorFrontiers.TR19.Effective
