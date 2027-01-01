import Mathlib.LinearAlgebra.Matrix.Trace

namespace KSRees

variable {ι R : Type} [CommRing R]
variable {v : ι → ℕ} {a b : ℕ} {A B : Matrix ι ι R}

def admits (v : ι → ℕ) (a : ℕ) (A : Matrix ι ι R) : Prop :=
  ∀ i j, a + v j < v i → A i j = 0

def change (w : R) (v : ι → ℕ) (a : ℕ) (A : Matrix ι ι R) : Matrix ι ι R :=
  Matrix.of fun i j => w^(a+v j-v i)*A i j

theorem enough (A : Matrix ι ι R) (h : ∀ i, v i ≤ a) : admits v a A := by
  intro i j e
  have := h i
  omega

theorem change_scalar (w : R) (ha : admits v a A) (p b : ℕ) :
    change w v (b+a) (w^p • A) = w^(b+p) • change w v a A := by
  ext i j
  simp only [change, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases h : a + v j < v i
  · simp [ha i j h]
  rw [← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add]
  congr 2
  omega

variable [Fintype ι]

theorem admits_mul (ha : admits v a A) (hb : admits v b B) :
    admits v (a+b) (A*B) := by
  intro i j hij
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases h : a + v k < v i
  · rw [ha i k h, zero_mul]
  rw [hb k j (by omega), mul_zero]

theorem change_mul (w : R) (ha : admits v a A) (hb : admits v b B) :
    change w v a A * change w v b B = change w v (a+b) (A*B) := by
  ext i j
  simp only [change,Matrix.mul_apply, Matrix.of_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  by_cases h : a + v k < v i
  · simp [ha i k h]
  by_cases g : b + v j < v k
  · simp [hb k j g]
  rw [mul_mul_mul_comm, ← pow_add]
  congr 2
  omega

theorem change_trace (w : R) (v : ι → ℕ) (a : ℕ) (A : Matrix ι ι R) :
    (change w v a A).trace = w^a * A.trace := by
  simp [Matrix.trace, Matrix.diag_apply, change, Finset.mul_sum]

theorem observed (w : R) (ha : admits v a A) (hb : admits v b B) :
    (change w v a A * change w v b B).trace = w^(a+b) * (A*B).trace := by
  rw [change_mul w ha hb,change_trace]

variable [DecidableEq ι]

omit [Fintype ι] in
theorem admits_one (v : ι → ℕ) : admits v 0 (1 : Matrix ι ι R) := by
  intro i j h
  apply Matrix.one_apply_ne
  intro e
  subst j
  omega

omit [Fintype ι] in
theorem change_one (w : R) (v : ι → ℕ) :
    change w v 0 (1 : Matrix ι ι R) = 1 := by
  ext i j
  by_cases h : i = j
  · subst j
    simp [change]
  simp [change, h]

theorem change_inverse (w : R) (ha : admits v 0 A) (hb : admits v 0 B)
    (h : A*B=1) : change w v 0 A * change w v 0 B = 1 := by
  rw [change_mul w ha hb,h,change_one]

theorem change_pow (w : R) (ha : admits v a A) (n : ℕ) :
    admits v (n*a) (A^n) ∧ (change w v a A)^n = change w v (n*a) (A^n) := by
  induction n with
  | zero =>
    simp only [pow_zero, zero_mul]
    exact ⟨admits_one v,(change_one w v).symm⟩
  | succ n ih =>
    rw [Nat.succ_mul,pow_succ,pow_succ,ih.2,change_mul w ih.1 ha]
    exact ⟨admits_mul ih.1 ha,rfl⟩

end KSRees