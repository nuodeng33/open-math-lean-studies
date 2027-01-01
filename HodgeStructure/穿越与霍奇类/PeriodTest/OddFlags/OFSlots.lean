import OFGauge

namespace OddFlags

variable {A : Type} [Ring A]

def toeplitz (f : ℕ → A) (i j : ℕ) : A :=
  if j ≤ i then f (i-j) else 0

def shift (s : ℕ) (X : ℕ → ℕ → A) (i j : ℕ) : A :=
  if s ≤ i then X (i-s) j else 0

def moved (s : ℕ) (f : ℕ → A) : A :=
  shift s (toeplitz f) (s+1) 0

def fixed (s : ℕ) (f : ℕ → A) : A :=
  ∑ i ∈ Finset.range (s+1), toeplitz f (i+1) i

theorem head (s : ℕ) (f : ℕ → A) :
    moved s f = f 1 := by simp [moved,shift,toeplitz]

theorem each (s : ℕ) (f : ℕ → A) :
    fixed s f = (s+1) • f 1 := by simp [fixed,toeplitz]

theorem factor (s : ℕ) (f : ℕ → A) :
    moved s f + fixed s f = (s+2) • f 1 := by
  rw [head, each, add_comm]
  exact (succ_nsmul _ _).symm

end OddFlags
