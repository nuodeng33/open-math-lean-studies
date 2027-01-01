import Mathlib.LinearAlgebra.Matrix.Trace

namespace OddFlags

variable {ι F : Type} [Fintype ι] [DecidableEq ι] [CommRing F]

abbrev Sq (ι F : Type) := Matrix ι ι F

omit [DecidableEq ι] in
theorem filtered_trace (L B : Sq ι F) (r : ι → ℕ)
    (strict : ∀ i j, r j ≤ r i → L i j = 0)
    (upper : ∀ i j, r j < r i → B i j = 0) :
    Matrix.trace (L * B) = 0 := by
  unfold Matrix.trace
  apply Finset.sum_eq_zero
  intro i _
  rw [Matrix.diag_apply, Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro j _
  by_cases h : r j ≤ r i
  · rw [strict i j h, zero_mul]
  · rw [upper j i (by omega), mul_zero]

def change (L : Sq ι F) (P : (Sq ι F)ˣ) : Sq ι F :=
  (↑P⁻¹ : Sq ι F) * L * (↑P : Sq ι F)

def delta (D : Sq ι F → Sq ι F) (P : (Sq ι F)ˣ) : Sq ι F :=
  D (↑P : Sq ι F) * (↑P⁻¹ : Sq ι F)

def score (D : Sq ι F → Sq ι F) (L : Sq ι F) (P : (Sq ι F)ˣ) : F :=
  Matrix.trace (L * delta D P)

theorem add_gauge (D : Sq ι F → Sq ι F)
    (rule : ∀ A B, D (A*B) = D A*B + A*D B)
    (L : Sq ι F) (P Q : (Sq ι F)ˣ) :
    score D L (P*Q) = score D L P + score D (change L P) Q := by
  unfold score change delta
  rw [Units.val_mul, rule, mul_inv_rev, Units.val_mul, add_mul,
    mul_add, Matrix.trace_add]
  congr 1
  · simp only [← mul_assoc]
    rw [mul_assoc (L * D (↑P)) (↑Q) (↑Q⁻¹), Units.mul_inv, mul_one]
  · rw [← mul_assoc _ _ (↑P⁻¹ : Sq ι F), ← mul_assoc,
      Matrix.trace_mul_comm _ (↑P⁻¹ : Sq ι F)]
    simp only [mul_assoc]

theorem common_flag (D : Sq ι F → Sq ι F)
    (rule : ∀ A B, D (A*B) = D A*B + A*D B)
    (L : Sq ι F) (P Q R : (Sq ι F)ˣ)
    (r : ι → ℕ) (common : P*Q = R)
    (strict : ∀ i j, r j ≤ r i → change L P i j = 0)
    (upper : ∀ i j, r j < r i → delta D Q i j = 0) :
    score D L R = score D L P := by
  rw [← common, add_gauge D rule]
  have hh : score D (change L P) Q = 0 :=
    filtered_trace _ _ r strict upper
  rw [hh, add_zero]

theorem split_blocks (D : Sq ι F → Sq ι F)
    (rule : ∀ A B, D (A*B) = D A*B + A*D B)
    (L : Sq ι F) (P Q B : (Sq ι F)ˣ)
    (r : ι → ℕ) (same : score D L (P*B) = score D L (Q*B))
    (diag : ∀ i j, r i = r j → change L P i j = change L Q i j)
    (off : ∀ i j, r i ≠ r j → delta D B i j = 0) :
    score D L P = score D L Q := by
  have h : score D (change L P) B = score D (change L Q) B := by
    unfold score Matrix.trace
    apply Finset.sum_congr rfl
    intro i _
    rw [Matrix.diag_apply, Matrix.diag_apply, Matrix.mul_apply, Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hr : r i = r j
    · rw [diag i j hr]
    · rw [off j i (Ne.symm hr), mul_zero, mul_zero]
  rw [add_gauge D rule, add_gauge D rule, h] at same
  exact add_right_cancel same

theorem two_flags (D : Sq ι F → Sq ι F)
    (rule : ∀ A B, D (A*B) = D A*B + A*D B)
    (L : Sq ι F) (P Q B R S C J : (Sq ι F)ˣ) (lo hi r : ι → ℕ)
    (commonP : (P*B)*R = C) (commonQ : (Q*B)*S = C*J)
    (constant : D (↑J : Sq ι F) = 0)
    (diag : ∀ i j, r i = r j → change L P i j = change L Q i j)
    (off : ∀ i j, r i ≠ r j → delta D B i j = 0)
    (strictP : ∀ i j, lo j ≤ lo i → change L (P*B) i j = 0)
    (strictQ : ∀ i j, hi j ≤ hi i → change L (Q*B) i j = 0)
    (upperP : ∀ i j, lo j < lo i → delta D R i j = 0)
    (upperQ : ∀ i j, hi j < hi i → delta D S i j = 0) :
    score D L P = score D L Q := by
  apply split_blocks D rule L P Q B r _ diag off
  rw [← common_flag D rule L _ R C lo commonP strictP upperP,
      ← common_flag D rule L _ S (C*J) hi commonQ strictQ upperQ, add_gauge D rule]
  simp [score, delta, constant]

end OddFlags
