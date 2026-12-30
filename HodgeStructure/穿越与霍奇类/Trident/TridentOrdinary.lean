import TridentCoefficients
import Mathlib.Algebra.Field.Basic
namespace Cross

def point (s d : ℤ) (j : Bool) : ℚ := ((iso s d j ⟨0,1,0,0⟩).r : ℤ)
def ordinary (s d : ℤ) (j : Bool) (x : Row) (z : Star) (q : ℚ) : ℚ :=
  point s d j * mix s d j x z - low s d j x * q

def measure (s d : ℤ) (j : Bool) (x y : Row) (z : Star) (q : ℚ) : ℚ :=
  ordinary s d j x z q * (-(point s d j * low s d j y)) +
  point s d j * low s d j x * ordinary s d j y z q

theorem point_ne {s : ℤ} (hs : s ≠ 0) (d : ℤ) (j : Bool) :
    point s d j ^ 2 ≠ 0 := by
  apply pow_ne_zero
  unfold point
  rw [point_rank]
  cases j <;> simp [hs]

theorem measure_value (s d : ℤ) (j : Bool) (x y : Row) (z : Star) (q : ℚ) :
    measure s d j x y z q = point s d j ^ 2 * (xi s d x y z : ℚ) := by
  rw [←join_value s d j]
  simp only [measure, ordinary, joined, Int.cast_add, Int.cast_mul, Int.cast_neg]
  ring

theorem recover_ordinary {s d : ℤ} (hs : s ≠ 0) (j : Bool)
    (x y : Row) (z : Star) (q u : ℚ)
    (h : point s d j ^ 2 * u = measure s d j x y z q) :
    u = (xi s d x y z : ℚ) :=
  mul_left_cancel₀ (point_ne hs d j) (h.trans (measure_value _ _ _ _ _ _ _))

end Cross
