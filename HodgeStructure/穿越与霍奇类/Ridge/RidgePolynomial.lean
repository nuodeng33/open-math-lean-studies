import RidgeGap
import Mathlib.Tactic.FieldSimp

namespace Ridge
open Finset
noncomputable section

def poly {R : Type*} [CommRing R] (n : ℕ) (c : ℕ → R) (x : R) :=
  ∑ i ∈ range (n+1), c i * x ^ i

theorem separate {R : Type*} [CommRing R] (n : ℕ) (c : ℕ → R) (a v q : R) :
    poly n c (a + q*v) = poly n c a + q * residual n c a v q := by
  unfold poly residual
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [expand, mul_add, mul_left_comm (c i) q]

theorem read_top {n r D : ℕ} {c : ℕ → ℤ} (hn : c n = (D:ℤ)*r) (l j : ℚ) :
    poly n (fun i => (c i : ℚ)) (l*j) =
    top n ((((D*n.factorial:ℕ):ℚ)*r)*l^n) j +
    low n (fun i => (c i : ℚ)*l^i) j := by
  rw [poly,sum_range_succ,add_comm,hn,top,low,Pi.smul_apply,smul_eq_mul,
    Int.cast_mul,Int.cast_natCast,Int.cast_natCast,Nat.cast_mul,mul_pow]
  congr 1
  · have hf : (n.factorial:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    field_simp
  · apply Finset.sum_congr rfl
    intro i _
    rw [mul_pow,mul_assoc]

variable {V : Type*} (Q : Quad V) (m n : ℕ) (c : ℕ → ℤ)

def noise (x : V) (t : ℚ) : ℚ :=
  residual n (fun i => (c i : ℚ)) (Q.l x * t) (m*t^2) (Q.q x)

theorem noise_int (x : V) : integralOn (noise Q m n c x) n := by
  intro j _
  refine ⟨residual n c (Q.l x * j) (m*(j:ℤ)^2) (Q.q x),?_⟩
  rw [noise, ← int_residual]
  push_cast
  rfl

end
end Ridge
