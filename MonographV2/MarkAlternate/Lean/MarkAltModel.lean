import MarkAltField
/-! Ordinary polynomial arithmetic for the split-arm differential.
Lists start at degree zero. Higher zero coefficients may be retained. -/
namespace MF25.MarkAlt
set_option autoImplicit false
set_option maxHeartbeats 1000000

abbrev Row := List K

def plus : Row → Row → Row
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x+y) :: plus xs ys

def times (a : K) (p : Row) : Row :=
  if a=0 then [] else p.map (a * ·)

def minus (p q : Row) := plus p (times (-1) q)

def prod : Row → Row → Row
  | [], _ => []
  | _ :: _, [] => []
  | a :: p, q => plus (times a q) (0 :: prod p q)

local infixl:65 " +++ " => plus
local infixl:65 " ⊟ " => minus
local infixl:70 " *** " => prod
local infixr:72 " **: " => times

def L : Row := [0,2,2,0,1]
def H : Row := [0,4,0,35*1032981,-4,6,6,0,1]
def top : Row := H *** L
def x1 : Row := [0,1]
def x2 : Row := [0,0,1]
def half : K := 1032981
def quart : K := 1549471

def part (a b c d : K) : Row :=
  (a **: H) +++ (b **: L) +++ (c **: x2) +++ (d **: x1)

def readout (a b c d e f : K) : Row :=
  a **: top +++ part b c d e +++ [f]

/-- Four U coordinates, scale, three non-monic arm entries, and six readout weights. -/
abbrev Arm := Fin 14 → K

def J (k : Arm) : Row := top +++ half **: part (k 0) (k 1) (k 2) (k 3)
def Q (k : Arm) : Row := part 1 (k 5) (k 6) (k 7)

def value (k : Arm) : Row :=
  J k *** J k ⊟ (k 4*quart) **: (Q k *** Q k) +++
    readout (k 8) (k 9) (k 10) (k 11) (k 12) (k 13)

def flag (c : Fin 43) (r : ℕ) : K := if c.val=r then 1 else 0

def dl (c : Fin 43) : Row :=
  if c.val < 2 then [0,flag c 1,flag c 0] else []

def dh (c : Fin 43) : Row :=
  if 2 ≤ c.val ∧ c.val < 8 then
    [0,flag c 7,flag c 6,flag c 5,flag c 4,flag c 3,flag c 2]
  else []

def dt (c : Fin 43) : Row := dh c *** L +++ H *** dl c

def change (c : Fin 43) (a b d : K) : Row :=
  a **: dt c +++ b **: dh c +++ d **: dl c

def readColumn (c : Fin 43) (r : ℕ) : Row :=
  if r ≤ c.val ∧ c.val < r+6 then
    readout (flag c r) (flag c (r+1)) (flag c (r+2))
      (flag c (r+3)) (flag c (r+4)) (flag c (r+5))
  else []

/-- r=8 and r=22 give the two independent fourteen-coordinate arm blocks. -/
def differential (k : Arm) (r : ℕ) (c : Fin 43) : Row :=
  if c.val < 8 ∨ r ≤ c.val ∧ c.val < r+14 then
    let du := part (flag c r) (flag c (r+1)) (flag c (r+2)) (flag c (r+3))
    let dq := part 0 (flag c (r+5)) (flag c (r+6)) (flag c (r+7))
    let dj := dt c +++ half **: (du +++ change c 0 (k 0) (k 1))
    let dk := dq +++ change c 0 1 (k 5)
    2 **: (J k *** dj) ⊟
      quart **: (flag c (r+4) **: (Q k *** Q k) +++ (2*k 4) **: (Q k *** dk)) +++
      readColumn c (r+8) +++ change c (k 8) (k 9) (k 10)
  else []

/-- Product rule with the derivative of both bases, of the denominator
and of beta. The reciprocal of the head difference is checked separately. -/
def column (F G : Row) (a b : Arm) (beta recip : K) (c : Fin 43) : Row :=
  let dy := differential a 8 c
  let dw := differential b 22 c
  let dg := recip **: (dw ⊟ dy ⊟ (flag c 22 - flag c 8) **: G)
  let df := dy ⊟ flag c 36 **: G ⊟ beta **: dg
  df *** G +++ F *** dg +++ change c (-3) 1 3 +++ readColumn c 37

def jacobian (F G : Row) (a b : Arm) (beta recip : K) : Mat 43 43 :=
  fun i c => (column F G a b beta recip c).getD i.val 0

end MF25.MarkAlt
