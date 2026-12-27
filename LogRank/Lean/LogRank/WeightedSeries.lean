module

public import LogRank.InertiaProtocol

/-!
Finite weighted sums of dimensions at a variable parameter.
Using a variable parameter lets the cost distinguish linear
generators from quadratic remainder terms.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Weighted

variable {z : ℝ} {a b c : ℕ → ℕ}

def value (z : ℝ) (a : ℕ → ℕ) : ℕ → ℝ
  | 0 => a 0
  | k+1 => value z a k + z^(k+1)*a (k+1)

theorem nonneg (hz : 0 ≤ z) (a : ℕ → ℕ) (k : ℕ) : 0 ≤ value z a k := by
  induction k with
  | zero => exact Nat.cast_nonneg _
  | succ k ih => exact add_nonneg ih (by positivity)

theorem mono (hz : 0 ≤ z) (h : ∀ i, a i ≤ b i) (k : ℕ) :
    value z a k ≤ value z b k := by
  induction k with
  | zero => exact Nat.cast_le.mpr (h 0)
  | succ k ih =>
    exact add_le_add ih (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (h _)) (by positivity))

theorem inc (hz : 0 ≤ z) (a : ℕ → ℕ) (k : ℕ) :
    value z a k ≤ value z a (k+1) :=
  le_add_of_nonneg_right (by positivity)

theorem offset (z : ℝ) (a : ℕ → ℕ) (k : ℕ) :
    value z a (k+1) = (a 0:ℝ) + z*value z (fun i => a (i+1)) k := by
  induction k with
  | zero => simp [value]
  | succ k ih =>
    rw [value.eq_2 z a (k+1), ih, value.eq_2, pow_succ' z (k+1)]
    ring

theorem split_le (hz : 0 ≤ z) (h : c 0 ≤ a 0) (hs : ∀ i, c (i+1) ≤ a (i+1) + b i)
    (k : ℕ) : value z c (k+1) ≤ value z a (k+1) + z*value z b k := by
  induction k with
  | zero =>
    simpa only [value,zero_add,pow_one,mul_add,Nat.cast_add,add_assoc] using
      add_le_add ((Nat.cast_le (α := ℝ)).mpr h) (mul_le_mul_of_nonneg_left
        ((Nat.cast_le (α := ℝ)).mpr (hs 0)) hz)
  | succ k ih =>
    rw [value.eq_2 z c (k+1),value.eq_2 z a (k+1),value.eq_2 z b k]
    apply (add_le_add ih (mul_le_mul_of_nonneg_left
      ((Nat.cast_le (α := ℝ)).mpr (hs (k+1))) (pow_nonneg hz (k+1+1)))).trans_eq
    rw [Nat.cast_add,pow_succ' z (k+1)]
    ring

theorem le_split (hz : 0 ≤ z) (h : a 0 ≤ c 0) (hs : ∀ i, a (i+1) + b i ≤ c (i+1))
    (k : ℕ) : value z a (k+1) + z*value z b k ≤ value z c (k+1) := by
  induction k with
  | zero =>
    simpa only [value,zero_add,pow_one,mul_add,Nat.cast_add,add_assoc] using
      add_le_add ((Nat.cast_le (α := ℝ)).mpr h) (mul_le_mul_of_nonneg_left
        ((Nat.cast_le (α := ℝ)).mpr (hs 0)) hz)
  | succ k ih =>
    rw [value.eq_2 z c (k+1),value.eq_2 z a (k+1),value.eq_2 z b k]
    apply le_trans _ (add_le_add ih (mul_le_mul_of_nonneg_left
      ((Nat.cast_le (α := ℝ)).mpr (hs (k+1))) (pow_nonneg hz (k+1+1))))
    rw [Nat.cast_add,pow_succ' z (k+1)]
    exact le_of_eq (by ring)

end LogRank.Weighted
