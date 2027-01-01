import LiftWitnessEdges

namespace LiftWitness

theorem two_last (n : ℕ) :
    twoInterleave (n+1) = twoInterleave n + oneInterleave (n+1)*(-1:ℤ)^(n+1) := by
  unfold twoInterleave oneInterleave
  rw [Finset.sum_range_succ _ (n+1),Finset.sum_mul]
  simp only [pow_add]

theorem two_even (n : ℕ) : twoInterleave (2*n) = (n:ℤ)+1 := by
  induction n with
  | zero => simp [twoInterleave]
  | succ n ih =>
    rw [show 2*(n+1) = 2*n+1+1 by omega,two_last,two_last,ih,one_odd,
      show 2*n+1+1 = 2*(n+1) by omega,one_even,even_pow]
    simp

def pairs : ℕ → ℤ
  | 0 => 1
  | n+1 => pairs n * twoInterleave (2*n)

theorem pairs_count (n : ℕ) : pairs n = n.factorial := by
  induction n with
  | zero => simp [pairs]
  | succ n ih => rw [pairs,ih,two_even,Nat.factorial_succ]; push_cast; ring

theorem head_count (n : ℕ) : oneInterleave (2*n) * pairs n = n.factorial := by
  rw [one_even,pairs_count,one_mul]

end LiftWitness
