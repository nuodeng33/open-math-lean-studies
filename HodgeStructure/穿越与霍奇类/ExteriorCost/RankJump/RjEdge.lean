import RjThreshold

namespace RankJump

def regular (N m d a s : ℕ) :=
  s = high N m ∧ 3*a + 2*s + 2 ≤ 2*N ∧
  2*a + s ≥ N ∧ a + s + (a+1)/2 < N ∧ a ≥ 2*d+1

def secant (N m d a s : ℕ) :=
  s = low d m ∧ a ≤ 2*d ∧ a+1 ≥ 2*d ∧ m+4*d+5 ≥ 2*N ∧
  s ≥ (N-1)/2+1 ∧ s ≥ (N-1) - (N-1)/2+1

theorem edge {N m d : ℕ} (large : 20*d < N) (old : N ≤ m) (sd : 2 ≤ d) :
    ∃ a s dim, m = a+2*s ∧ 2 ≤ s ∧ s = first N d m + 1 ∧
      dim + N + s = 2*m+1 ∧ (regular N m d a s ∨ secant N m d a s) := by
  let s := min (high N m) (low d m)
  refine ⟨m-2*s, s, 2*m+1-N-s, ?_⟩
  by_cases h : high N m < low d m
  · unfold first regular
    dsimp only [s]
    rw [min_eq_left h.le]
    unfold high low at *
    omega
  · unfold first secant
    dsimp only [s]
    rw [min_eq_right (le_of_not_gt h)]
    unfold high low at *
    omega

end RankJump
