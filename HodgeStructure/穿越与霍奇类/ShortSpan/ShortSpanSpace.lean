import ShortSpanRead

namespace ShortSpan

open Module

variable {I J : Type*} [Fintype I] {A : J → I → ℤ} {N : ℕ}

def limited (N : ℕ) (z : I → ℤ) := ∀ i, |z i| ≤ (N : ℤ)

def shortSet (A : J → I → ℤ) (N : ℕ) : Set (I → ℤ) :=
  {z | lift z ∈ full A ∧ limited N z}

def short (A : J → I → ℤ) (N : ℕ) :=
  Submodule.span ℚ (lift '' shortSet A N)

theorem inside : short A N ≤ full A := by
  apply Submodule.span_le.mpr
  rintro _ ⟨z, hz, rfl⟩
  exact hz.1

def point (x : I → Fin (N + 1)) (i : I) := ((x i).val : ℤ)

omit [Fintype I] in
theorem point_nn (x : I → Fin (N + 1)) (i : I) :
    0 ≤ point x i ∧ point x i ≤ N := by
  unfold point; omega

omit [Fintype I] in
theorem diff_bound (x y : I → Fin (N + 1)) :
    limited N (point x - point y) := by
  intro i
  have hx := point_nn x i
  have hy := point_nn y i
  rw [Pi.sub_apply, abs_le]
  omega

theorem read_bound {h : ℕ} {a : I → ℤ} (ha : limited h a) (x : I → Fin (N + 1)) :
    |value a (point x)| ≤ ((Fintype.card I * h * N : ℕ) : ℤ) := by
  unfold value
  calc
    _ ≤ ∑ i, |a i * point x i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : I, (h : ℤ) * N := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [abs_mul, abs_of_nonneg (point_nn x i).1]
      exact mul_le_mul (ha i) (point_nn x i).2 (point_nn x i).1 (by omega)
    _ = _ := by simp [mul_assoc]

end ShortSpan
