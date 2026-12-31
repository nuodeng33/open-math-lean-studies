import FlagSquare
import Mathlib.Data.Nat.Choose.Basic

namespace FixedTail

open FixedFlag

def level (f : Flag) := threshold (f.c 0) (f.u 0) (f.t 0)

theorem start (f : Flag) (t : ℕ) :
    f.t t ≤ level f - t := by
  let u := f.c 0 + surface (f.c 0) (f.u 0) + 3
  let q := three (f.c 0) (f.u 0) (f.t 0)
  have h : level f = u + q := rfl
  have hb (j : ℕ) : f.t j ≤ q := three_count f j
  by_cases hi : t ≤ u
  · have := hb t
    omega
  · have hd := descent (three_drop f) (t-u)
    change f.t (u + (t-u)) ≤ f.t u - (t-u) at hd
    rw [Nat.add_sub_of_le (by omega : u ≤ t)] at hd
    have := hb u
    omega

def cap (d w i : ℕ) := Nat.choose (w-i+d) (d+1)

theorem vanish (d w i : ℕ) (h : w ≤ i) : cap d w i = 0 := by
  apply Nat.choose_eq_zero_of_lt
  omega

theorem step (d w i : ℕ) :
    cap (d+1) w i = cap d w i + cap (d+1) w (i+1) := by
  by_cases h : w ≤ i
  · rw [vanish _ _ _ h, vanish _ _ _ h, vanish _ _ _ (by omega : w ≤ i+1)]
  · unfold cap
    rw [show w-i+(d+1) = w-i+d+1 by omega, Nat.choose_succ_succ',
        show w-(i+1)+(d+1) = w-i+d by omega]

theorem boundary (d w i k : ℕ) :
    sum (fun j => cap d w (i+j)) k + cap (d+1) w (i+k) = cap (d+1) w i := by
  induction k with
  | zero => simp [sum]
  | succ k ih =>
    rw [sum, ← Nat.add_assoc i k, Nat.add_assoc, ← step, ih]

theorem constant_cap (d w i : ℕ) : cap d w i ≤ cap d w 0 := by
  exact Nat.choose_le_choose _ (by omega : w-i+d ≤ w-0+d)

end FixedTail
