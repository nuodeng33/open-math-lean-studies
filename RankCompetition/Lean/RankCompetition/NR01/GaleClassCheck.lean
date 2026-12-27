module

public import RankCompetition.NR01.GaleClassPack

/-!
# Certificate tests for a choice of catalogue entry
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Gale

namespace Classify

open Bits

def allBelow (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | k+1 => f k && allBelow f k

def collect (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => f k ||| collect f k

def send (d i : ℕ) := if d < 9 then (d+i)%9 else (d-i)%9

def wrap (d i : ℕ) : Bool :=
  if d < 9 then decide (9 ≤ d+i) else decide (d-i < 9)

def parity (m c d i : ℕ) :=
  Bool.xor (Bool.xor (m.testBit (send d i)) (c.testBit i)) (wrap d i)

def aligned (m c d : ℕ) :=
  allBelow (fun i => parity m c d i == parity m c d 0) 9

def move (d x : ℕ) :=
  collect (fun i => if x.testBit i then bit (send d i) else 0) 9

def includeFace (u : ℕ) :=
  let j := place u
  if raw j == u then bit (10*j) else 0

def inventory (d : ℕ) (z : Roster) :=
  collect (fun k => includeFace (move d (z.entry k))) z.size

def accept (m t : ℕ) :=
  let x := choices m t
  let a := hint m x
  let z := catalogue (a/18)
  let d := a%18
  decide (x%1023 < 25) ||
    (decide (a/18 < 32) && aligned m z.sign d && ((x &&& inventory d z) == x))

def sweep (a k : ℕ) :=
  allBelow (fun m => allBelow (fun t => accept (a+m) t) 256) k


end Classify

end RankCompetition.NR01.Gale
