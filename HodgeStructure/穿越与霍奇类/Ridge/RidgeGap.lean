import RidgeSmooth

namespace Ridge
open Finset

def gap {R : Type*} [CommRing R] (a v q : R) : ℕ → R
  | 0 => 0
  | i+1 => gap a v q i * (a+q*v) + a^i*v

theorem expand {R : Type*} [CommRing R] (a v q : R) (i : ℕ) :
    (a+q*v)^i = a^i + q * gap a v q i := by
  induction i with
  | zero => simp [gap]
  | succ i ih =>
    rw [pow_succ,ih,gap,pow_succ]
    ring

theorem int_gap (a v q : ℤ) (i : ℕ) :
    gap (a:ℚ) v q i = (gap a v q i : ℤ) := by
  induction i with
  | zero => simp [gap]
  | succ i ih =>
    rw [gap,gap,ih]
    push_cast
    rfl

def residual {R : Type*} [CommRing R] (n : ℕ) (c : ℕ → R) (a v q : R) :=
  ∑ i ∈ range (n+1), c i * gap a v q i

theorem int_residual (n : ℕ) (c : ℕ → ℤ) (a v q : ℤ) :
    residual n (fun i => (c i : ℚ)) a v q = (residual n c a v q : ℤ) := by
  simp only [residual,int_gap,Int.cast_sum,Int.cast_mul]

end Ridge
