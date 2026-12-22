module

public import EvenAnchor.Columns

/-! Compute every entry before taking the determinant. The coefficient matrix has integral entries. -/
@[expose] public section
namespace MultiplicationBudget.Even32.Manuscript
open Polynomial Filter Topology
open scoped Matrix
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000
noncomputable section


def q0 (k : ℕ) : ℤ :=
  (if k = 0 then 64 else 0) +
  (if k = 1 then -128 else 0) +
  (if k = 2 then 128 else 0) +
  (if k = 3 then -64 else 0) +
  (if k = 4 then -16 else 0) +
  (if k = 5 then 64 else 0) +
  (if k = 6 then -64 else 0) +
  (if k = 7 then 32 else 0) +
  (if k = 8 then -4 else 0) +
  (if k = 9 then -8 else 0) +
  (if k = 10 then 8 else 0) +
  (if k = 11 then -4 else 0) +
  (if k = 12 then 1 else 0)

lemma coeff_q0 (k : ℕ) : (d₀^2).coeff k = (q0 k:ℝ) := by
  have h : d₀^2 =
      C ((64:ℤ):ℝ)*X^0 +
      C ((-128:ℤ):ℝ)*X^1 +
      C ((128:ℤ):ℝ)*X^2 +
      C ((-64:ℤ):ℝ)*X^3 +
      C ((-16:ℤ):ℝ)*X^4 +
      C ((64:ℤ):ℝ)*X^5 +
      C ((-64:ℤ):ℝ)*X^6 +
      C ((32:ℤ):ℝ)*X^7 +
      C ((-4:ℤ):ℝ)*X^8 +
      C ((-8:ℤ):ℝ)*X^9 +
      C ((8:ℤ):ℝ)*X^10 +
      C ((-4:ℤ):ℝ)*X^11 +
      C ((1:ℤ):ℝ)*X^12 := by
    unfold d₀
    simp only [map_intCast]
    norm_num
    ring
  rw [h]
  simp only [coeff_add,coeff_C_mul_X_pow,q0,Int.cast_add,apply_ite Int.cast,Int.cast_zero]

def q1 (k : ℕ) : ℤ :=
  (if k = 8 then 4 else 0) +
  (if k = 9 then 4 else 0) +
  (if k = 10 then 2 else 0)

lemma coeff_q1 (k : ℕ) : (2*c₀*d₀+e₀).coeff k = (q1 k:ℝ) := by
  have h : 2*c₀*d₀+e₀ =
      C ((4:ℤ):ℝ)*X^8 +
      C ((4:ℤ):ℝ)*X^9 +
      C ((2:ℤ):ℝ)*X^10 := by
    unfold c₀ d₀ e₀
    simp only [map_intCast]
    norm_num
    ring
  rw [h]
  simp only [coeff_add,coeff_C_mul_X_pow,q1,Int.cast_add,apply_ite Int.cast,Int.cast_zero]

def q2 (k : ℕ) : ℤ :=
  (if k = 0 then -32 else 0) +
  (if k = 1 then -32 else 0) +
  (if k = 2 then -16 else 0) +
  (if k = 8 then 2 else 0) +
  (if k = 9 then 2 else 0) +
  (if k = 10 then 1 else 0)

lemma coeff_q2 (k : ℕ) : (c₀*d₀).coeff k = (q2 k:ℝ) := by
  have h : c₀*d₀ =
      C ((-32:ℤ):ℝ)*X^0 +
      C ((-32:ℤ):ℝ)*X^1 +
      C ((-16:ℤ):ℝ)*X^2 +
      C ((2:ℤ):ℝ)*X^8 +
      C ((2:ℤ):ℝ)*X^9 +
      C ((1:ℤ):ℝ)*X^10 := by
    unfold c₀ d₀
    simp only [map_intCast]
    norm_num
    ring
  rw [h]
  simp only [coeff_add,coeff_C_mul_X_pow,q2,Int.cast_add,apply_ite Int.cast,Int.cast_zero]

def q3 (k : ℕ) : ℤ :=
  (if k = 0 then -8 else 0) +
  (if k = 1 then 8 else 0) +
  (if k = 2 then -4 else 0) +
  (if k = 4 then 2 else 0) +
  (if k = 5 then -2 else 0) +
  (if k = 6 then 1 else 0)

lemma coeff_q3 (k : ℕ) : (d₀).coeff k = (q3 k:ℝ) := by
  have h : d₀ =
      C ((-8:ℤ):ℝ)*X^0 +
      C ((8:ℤ):ℝ)*X^1 +
      C ((-4:ℤ):ℝ)*X^2 +
      C ((2:ℤ):ℝ)*X^4 +
      C ((-2:ℤ):ℝ)*X^5 +
      C ((1:ℤ):ℝ)*X^6 := by
    unfold d₀
    simp only [map_intCast]
    norm_num
    ring
  rw [h]
  simp only [coeff_add,coeff_C_mul_X_pow,q3,Int.cast_add,apply_ite Int.cast,Int.cast_zero]

def entry (k j : ℕ) : ℤ :=
  if j < 4 then if j ≤ k then q0 (k-j) else 0
  else if j < 10 then if j-4 ≤ k then q1 (k-(j-4)) else 0
  else if j < 13 then if j-10 ≤ k then q2 (k-(j-10)) else 0
  else if j-13 ≤ k then q3 (k-(j-13)) else 0

def integerMatrix : Matrix (Fin 16) (Fin 16) ℤ := fun i j => entry i.val j.val

theorem columns_matrix :
    LinearMap.toMatrix' (fderiv ℝ (lowMap value) 0).toLinearMap =
      (Int.castRingHom ℝ).mapMatrix integerMatrix := by
  rw [derivative_columns.2]
  ext i j
  change (columns j).coeff i.val = ((entry i.val j.val):ℝ)
  unfold columns entry
  split_ifs <;> simp_all only [coeff_mul_X_pow',coeff_q0,coeff_q1,coeff_q2,coeff_q3,
    Int.cast_zero,↓reduceIte]

end
end MultiplicationBudget.Even32.Manuscript
