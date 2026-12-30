import Mathlib.Data.Int.Basic
import Mathlib.Data.List.Basic

namespace Sector

def p (n : ℕ) : ℕ := 2*n+1

def label (n a : ℕ) : ℕ := 2*n-a

def row (n i j k : ℕ) : ℕ :=
  (if (i*k)%p n=1 then 2 else if (i*k)%p n=p n-1 then 0 else 1) +
  (if 2 * ((j*k)%p n) < p n then 1 else 0)

def units (n : ℕ) := (List.range (2*n)).map Nat.succ

def cert (n a i j : ℕ) : Bool :=
   (i == 1 && j == label n a) ||
   (units n).any (fun k => row n i j k != row n 1 (label n a) k)

def check (n a i : ℕ) := (units n).all (cert n a i)

def grid (n a : ℕ) := (List.range (p n)).all (check n a)

def pool (n : ℕ) := (List.range n).all (grid n)

set_option maxHeartbeats 2400000 in
theorem tab8_0 : grid 8 0 = true := by decide
set_option maxHeartbeats 2400000 in
theorem tab8_1 : grid 8 1 = true := by decide
set_option maxHeartbeats 2400000 in
theorem tab8_2 : grid 8 2 = true := by decide
set_option maxHeartbeats 2400000 in
theorem tab8_3 : grid 8 3 = true := by decide
set_option maxHeartbeats 2400000 in
theorem tab8_4 : grid 8 4 = true := by decide
set_option maxHeartbeats 2400000 in
theorem tab8_5 : grid 8 5 = true := by decide
set_option maxHeartbeats 2400000 in
theorem tab8_6 : grid 8 6 = true := by decide
set_option maxHeartbeats 2400000 in
theorem tab8_7 : grid 8 7 = true := by decide
set_option maxHeartbeats 2400000 in
theorem tab9_0 : grid 9 0 = true := by decide
set_option maxHeartbeats 2400000 in
theorem tab9_1 : grid 9 1 = true := by decide
set_option maxHeartbeats 2400000 in
theorem tab9_2 : grid 9 2 = true := by decide
set_option maxHeartbeats 2400000 in
theorem tab9_3 : grid 9 3 = true := by decide
set_option maxHeartbeats 2400000 in
theorem tab9_4 : grid 9 4 = true := by decide
set_option maxHeartbeats 2400000 in
theorem tab9_5 : grid 9 5 = true := by decide
set_option maxHeartbeats 2400000 in
theorem tab9_6 : grid 9 6 = true := by decide
set_option maxHeartbeats 2400000 in
theorem tab9_7 : grid 9 7 = true := by decide
set_option maxHeartbeats 2400000 in
theorem tab9_8 : grid 9 8 = true := by decide

theorem tables {n : ℕ} (h : n=8 ∨ n=9) : pool n = true := by
  rcases h with rfl | rfl
  · change [0,1,2,3,4,5,6,7].all (grid 8) = true
    simp [tab8_0,tab8_1,tab8_2,tab8_3,tab8_4,tab8_5,tab8_6,tab8_7]
  · change [0,1,2,3,4,5,6,7,8].all (grid 9) = true
    simp [tab9_0,tab9_1,tab9_2,tab9_3,tab9_4,tab9_5,tab9_6,tab9_7,tab9_8]

end Sector
