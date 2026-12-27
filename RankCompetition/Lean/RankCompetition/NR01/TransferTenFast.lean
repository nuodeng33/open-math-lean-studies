module

public import Mathlib.Data.Nat.Notation

/-! Packed finite sets of 30-bit words. An occupied field
can stay where it is or shift by a fixed number of fields.
The test checks that no occupied field is lost or merged. -/

@[expose] public section
set_option autoImplicit false
namespace RankCompetition.NR01.Odd.Ten.Fast

structure Layer where
  size : ℕ
  word : ℕ

def bank (n : ℕ) := (2^(32*n)-1) / (2^32-1)

def full (x : Layer) := bank x.size
def plane (x : Layer) (i : ℕ) := (x.word >>> i) &&& full x
def neg (x : Layer) (v : ℕ) := full x ^^^ v

structure Filtered where
  valid : Bool
  live : ℕ
  data : ℕ

def spread (v : ℕ) := v * (2^32-1)

def start (x : Layer) (v : ℕ) : Filtered :=
  let z := full x &&& v
  ⟨true,z,spread z &&& x.word⟩

def shift (n : ℕ) (p : Filtered) (j : ℕ) : Filtered :=
  let holes := bank n ^^^ p.live
  let pref := ((holes <<< (32*n))-holes) / (2^32-1)
  let move := (pref >>> j) &&& p.live
  let stay := p.live ^^^ move
  let d := 32 * 2^j
  let placed := move >>> d
  let new := (p.data &&& spread stay) ||| ((p.data &&& spread move) >>> d)
  ⟨p.valid && (placed <<< d == move) && (stay &&& placed == 0),stay ||| placed,new⟩

def slide (n : ℕ) (p : Filtered) : ℕ → Filtered
  | 0 => p
  | j+1 => shift n (slide n p j) j

def compress (x : Layer) (v : ℕ) :=
  slide x.size (start x v) (Nat.log2 x.size+1)

def equal (a b : Filtered) : Bool :=
  a.valid && b.valid && a.live == b.live && a.data == b.data

def advance (a : Filtered) (i : ℕ) : Filtered :=
  ⟨a.valid,a.live,a.data ||| (a.live <<< i)⟩

def link (a b : Layer) (s t i : ℕ) : Bool :=
  equal (advance (compress a s) i) (compress b t)

end RankCompetition.NR01.Odd.Ten.Fast
