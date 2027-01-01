import LiftWitnessReadout

namespace LiftWitness

variable {K : Type*} [CommRing K]

def rise (n : ℕ) (c : K) : Row K where
  head := ↑(oneInterleave (2*n) * pairs n) * c
  double := 0
  mixed _ := 0

theorem top_value (s n : ℕ) (c : K) :
    score s (rise n c) = (n.factorial : K) * c := by
  simp [score,rise,head_count]

theorem nonvanish [IsDomain K] [CharZero K] (s n : ℕ) {c : K} (hc : c ≠ 0) :
    score s (rise n c) ≠ 0 := by
  rw [top_value]
  apply mul_ne_zero _ hc
  exact Nat.cast_ne_zero.mpr (Nat.factorial_pos n).ne'

theorem distinguishes [IsDomain K] [CharZero K] (s n : ℕ) (a : ℕ → K)
    (c : K) (h : rise n c = face s a) : c = 0 := by
  by_contra hn
  apply nonvanish s n hn
  rw [h,cancel_total]

theorem two_left [IsDomain K] [CharZero K] (j : ℕ) (a : ℕ → K) :
    rise j (1:K) ≠ face (2*j+1) a := by
  intro he
  exact one_ne_zero (distinguishes _ _ _ _ he)

end LiftWitness
