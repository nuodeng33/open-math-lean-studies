import BraidSupportCross

/-! A table records one value at each reflection. Vanishing of all cross
measurements means that the entire table is one coboundary. -/

namespace BraidSupport

variable {I J K L : Type*} [Fintype K] [Fintype L]

def table (A : Matrix I K ℚ) (B : Matrix L J ℚ)
    (X : Matrix I L ℚ) (Y : Matrix K J ℚ) : Matrix I J ℚ := X * B - A * Y

theorem clean (A : Matrix I K ℚ) (B : Matrix L J ℚ) (X : Matrix I L ℚ)
    (Y : Matrix K J ℚ) (T : Matrix K L ℚ) :
    table A B (X + A * T) (Y + T * B) = table A B X Y := by
  rw [table, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, add_sub_add_right_eq_sub, table]

theorem descend (A : Matrix I K ℚ) (B : Matrix L J ℚ)
    (T : Matrix K L ℚ) : table A B (A * T) (T * B) = 0 := by
  rw [table, Matrix.mul_assoc, sub_self]

variable [Fintype I] [Fintype J] [DecidableEq K] [DecidableEq L]

theorem recover {A : Matrix I K ℚ} {B : Matrix L J ℚ}
    (P : Matrix K I ℚ) (Q : Matrix J L ℚ) (hp : P * A = 1) (hq : B * Q = 1)
    (X : Matrix I L ℚ) (Y : Matrix K J ℚ)
    (hz : ∀ i j, table A B X Y i j = 0) :
    ∃ T : Matrix K L ℚ, X = A * T ∧ Y = T * B := by
  have he : X * B = A * Y := sub_eq_zero.mp (Matrix.ext hz : table A B X Y = 0)
  have hy : Y = P * X * B := by
    rw [Matrix.mul_assoc, he, ← Matrix.mul_assoc P, hp, Matrix.one_mul]
  refine ⟨P * X, ?_, hy⟩
  calc
    X = X * (B * Q) := by rw [hq, Matrix.mul_one]
    _ = A * (P * X) := by
      rw [← Matrix.mul_assoc, he, hy, Matrix.mul_assoc A, Matrix.mul_assoc (P * X),
        hq, Matrix.mul_one]

end BraidSupport
