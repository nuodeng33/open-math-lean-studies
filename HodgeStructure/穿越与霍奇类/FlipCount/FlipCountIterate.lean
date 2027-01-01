import FlipCountRecur

namespace FlipCount

def step (j a b : ℕ) : ℕ := (46*b + (j+4)*(j+1)*a) % 149

def check : ℕ → ℕ → ℕ → ℕ → Bool
 | 0, _, _, _ => true
 | m+1, j, a, b => (a != 0) && check m (j+1) b (step j a b)

theorem actual : check 146 0 1 46 = true := by decide +kernel

theorem smaller (j a b : ℕ) : step j a b < 149 :=
  Nat.mod_lt _ (by decide)

theorem extract {m j a b : ℕ} (h : check (m+1) j a b = true) :
    a ≠ 0 ∧ check m (j+1) b (step j a b) = true := by
  simpa [check] using h

end FlipCount
