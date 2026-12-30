import Mathlib.Data.Int.Basic
import Mathlib.Data.List.Basic

namespace OnlyOrbit

inductive Case where
  | first
  | next
  | third
  | last
deriving DecidableEq, Repr

def p : Case → ℕ
 | .first => 17
 | _ => 19

def a : Case → ℕ
 | .third => 2
 | _ => 1

def b : Case → ℕ
 | .third | .last => 2
 | _ => 1

def row (s : Case) (i j k : ℕ) : ℕ :=
  (if (i*k)%p s=1 then 2 else if (i*k)%p s=p s-1 then 0 else 1) +
  (if (j*k*a s)%p s + (j*k*b s)%p s < p s then 1 else 0)

def units (s : Case) := (List.range (p s-1)).map Nat.succ

def cert (s : Case) (i j : ℕ) : Bool :=
   (i == 1 && j == p s-1) ||
   (units s).any (fun h => row s i j h != row s 1 (p s-1) h)

def check (s : Case) (i : ℕ) := (units s).all (cert s i)

def grid (s : Case) := (List.range (p s)).all (check s)

set_option maxHeartbeats 3500000 in
theorem check1 : grid .first = true := by decide
set_option maxHeartbeats 3500000 in
theorem check2 : grid .next = true := by decide
set_option maxHeartbeats 3500000 in
theorem check3 : grid .third = true := by decide
set_option maxHeartbeats 3500000 in
theorem check4 : grid .last = true := by decide

theorem tables (s : Case) : grid s = true := by
  cases s
  · exact check1
  · exact check2
  · exact check3
  · exact check4

end OnlyOrbit
