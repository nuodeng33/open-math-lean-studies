import TailRelative

namespace FixedTail

open FixedFlag

theorem floor_term (d k : ℕ) :
    k ^ (d+4) ≤ (d+4).factorial * (k+d+3).choose (d+4) := by
  rw [← Nat.descFactorial_eq_factorial_mul_choose]
  simpa using Nat.pow_sub_le_descFactorial (k+d+3) (d+4)

theorem noether (d k : ℕ) :
    (k+d+3).choose (d+4) + 1 ≤ (k+d+4).choose (d+4) := by
  rw [show k+d+4 = k+d+3+1 by omega, Nat.choose_succ_succ' (k+d+3) (d+3)]
  have h := Nat.choose_pos (n := k+d+3) (k := d+3) (by omega)
  rw [Nat.add_comm ((k+d+3).choose (d+3))]
  exact Nat.add_le_add_left h _

theorem ceiling (d w : ℕ) :
    (d+1).factorial * cap d w 0 ≤ (w+d) ^ (d+1) := by
  rw [cap, Nat.sub_zero, ← Nat.descFactorial_eq_factorial_mul_choose]
  exact Nat.descFactorial_le_pow _ _

theorem power {f : Flag} (h : Rows f) (d k m i : ℕ) (obstruction : ℕ)
    (hb : obstruction ≤ sum (fun j => h.row d (i+j)) m)
    (hn : (k+d+4).choose (d+4) ≤ obstruction + 1) :
    k^(d+4) ≤ ((d+2)*(d+3)*(d+4))*m*(level f+d)^(d+1) := by
  have hl := (obstruction_count h d i m obstruction hb).2
  have hh := noether d k
  have hc : (k+d+3).choose (d+4) ≤ m * cap d (level f) 0 := by omega
  calc
    _ ≤ _ := floor_term d k
    _ ≤ _ := Nat.mul_le_mul_left (d+4).factorial hc
    _ = ((d+2)*(d+3)*(d+4))*m*((d+1).factorial * cap d (level f) 0) := by
        rw [Nat.factorial_succ (d+3), Nat.factorial_succ (d+2), Nat.factorial_succ (d+1)]
        ring
    _ ≤ _ := Nat.mul_le_mul_left _ (ceiling d (level f))

theorem four {f : Flag} (h : Rows f) (k m : ℕ) (obstruction : ℕ)
    (hb : obstruction ≤ sum (fun j => h.row 0 (0+j)) m)
    (hn : (k+4).choose 4 ≤ obstruction + 1) :
    k^4 ≤ 24*m*level f := by
  simpa using power h 0 k m 0 obstruction hb hn

end FixedTail
