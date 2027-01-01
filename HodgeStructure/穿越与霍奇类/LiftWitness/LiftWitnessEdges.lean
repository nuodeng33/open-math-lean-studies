import LiftWitnessLabel

namespace LiftWitness

/-- Sum of signs for inserting a single letter in a word of length n.
Its 0-based index is the number of crossed letters. -/
def oneInterleave (n : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (n+1), (-1:ℤ)^i

/-- Signed sum over two increasing positions (i,j) among n+2 slots.
The second letter crosses j-1 old letters. -/
def twoInterleave (n : ℕ) : ℤ :=
  ∑ z ∈ Finset.range (n+1), ∑ i ∈ Finset.range (z+1), (-1:ℤ)^(i+z)

theorem even_pow (n : ℕ) : (-1:ℤ)^(2*n) = 1 := by
  rw [pow_mul]
  simp

theorem two_more (n : ℕ) :
    oneInterleave (n+1) = oneInterleave n + (-1:ℤ)^(n+1) :=
  Finset.sum_range_succ _ _

theorem one_even (n : ℕ) : oneInterleave (2*n) = 1 := by
  induction n with
  | zero => simp [oneInterleave]
  | succ n ih =>
    rw [show 2*(n+1) = 2*n+1+1 by omega,two_more,two_more,ih]
    rw [pow_succ,even_pow,pow_succ,pow_succ,even_pow]
    norm_num

theorem one_odd (n : ℕ) : oneInterleave (2*n+1) = 0 := by
  rw [two_more,one_even,pow_succ,even_pow]
  norm_num

end LiftWitness
