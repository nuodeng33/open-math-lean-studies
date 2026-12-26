module

public import RankCompetition.TR05.GrowthInduction

/-!
The remaining positive increments after a drop are distinct integers.
Their total is bounded by a triangular number.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset StructureCompetition.RealProjection
open scoped Classical
namespace RankCompetition.TR05.Group.Growth

variable (A : ℕ → ℕ) {N q : ℕ}

theorem capacity (mono : ∀ n, A n ≤ A (n+1))
    (drop : ∀ n, A n < N → A (n+1) < A n + q →
      A (n+2) - A (n+1) < A (n+1) - A n)
    (j : ℕ) (hj : A (j+1) < A j + q) :
    2*N ≤ 2*A j + (A (j+1) - A j) * (A (j+1) - A j + 1) := by
  generalize he : A (j+1) - A j = b
  induction b using Nat.strong_induction_on generalizing j with
  | ind b ih =>
    by_cases h : A j < N
    · have h' := drop j h hj
      have he' := mono j
      have ht := ih (A (j+2) - A (j+1)) (by omega) (j+1)
        (show A (j+2) < A (j+1) + q by omega) rfl
      have hx := Nat.mul_le_mul (show A (j+2)-A (j+1) ≤ b-1 by omega)
        (show A (j+2)-A (j+1)+1 ≤ b by omega)
      have hu : (b-1)*b+b = b*b := by
        rw [← Nat.succ_mul]
        have : Nat.succ (b-1) = b := by omega
        rw [this]
      rw [Nat.mul_succ]
      omega
    · omega

theorem linear_phase (h0 : A 0 = 0) (mono : ∀ n, A n ≤ A (n+1))
    (upper : ∀ n, A (n+1) ≤ A n + q)
    (drop : ∀ n, A n < N → A (n+1) < A n + q →
      A (n+2) - A (n+1) < A (n+1) - A n)
    (j : ℕ) (hj : 2*(j*q) + (q-1)*q < 2*N) :
    A (j+1) = (j+1)*q := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    have he : A j = j*q := by
      cases j with
      | zero => simpa using h0
      | succ k =>
        have le : k*q ≤ (k+1)*q := Nat.mul_le_mul_right q (Nat.le_succ k)
        exact ih k (by omega) (lt_of_le_of_lt (Nat.add_le_add_right
          (Nat.mul_le_mul_left 2 le) _) hj)
    rw [Nat.succ_mul,← he]
    apply le_antisymm (upper j)
    by_contra! h
    have ht := mono j
    have hh := capacity A mono drop j h
    have := Nat.mul_le_mul (show A (j+1) - A j ≤ q-1 by omega)
      (show A (j+1) - A j+1 ≤ q by omega)
    omega

end RankCompetition.TR05.Group.Growth
