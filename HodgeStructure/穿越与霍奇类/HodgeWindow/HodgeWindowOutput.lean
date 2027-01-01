import HodgeWindowPrime

namespace HodgeWindow

variable {I : Type*} {T : Motion I}

/-- The integral level-three calculation, on periodic vectors individually.
No finite rank or global finite-order assumption on the motion is needed. -/
theorem level_three (h : third T) (n : ℕ) (hn : 0 < n)
    {x : Grid I} (per : T^[n] x = x) : T x = x := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases e : n = 1
    · subst n; exact per
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd e
    obtain ⟨m,hm⟩ := hd
    have hm0 : 0 < m := Nat.pos_of_ne_zero (by intro ez; rw [ez,mul_zero] at hm; omega)
    have hm1 : m < n := by
      rw [hm]
      simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt hm0
    rw [hm, Nat.mul_comm p m, Function.iterate_mul] at per
    have eq : ⇑(T^m) = T^[m] := funext (move T m)
    rw [← eq] at per
    exact ih m hm1 hm0 ((move T m x).symm.trans (prime_fixed (raised h m) hp per))

theorem finite_fixed (h : third T) {x : Grid I}
    (per : x ∈ Function.periodicPts T) : T x = x := by
  obtain ⟨n,hn,hx⟩ := per
  exact level_three h n hn hx

end HodgeWindow
