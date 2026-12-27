module

public import RankCompetition.NR01.GaleTenCellTest

/-!
# Local implications and their finite replay
-/

@[expose] public section
set_option autoImplicit false
namespace RankCompetition.NR01.Odd.Ten.Forty.Check

open Verify

def low : ℕ := 2097151

/-- Each set bit in m marks rows in which column t has that gap. -/
def markRows (t m : ℕ) := col t &&& (repeatAll * m)

/-- A carry in every enabled field rules out all its possible rows. -/
def covered (h : Bool) (w : ℕ) : Bool :=
  let u := repeatAll * low
  (((w &&& u) + u) &&& top h) == top h

def same (x y a b : ℕ) : Bool :=
  (x == a && y == b) || (x == b && y == a)

def view (q i : ℕ) : ℕ := (q >>> (61*i)) % (2^61)

def step (z i : ℕ) : ℕ := (z >>> (128*i)) % (2^128)

def dir (q r : ℕ) := view q (r % 16)

def place (r : ℕ) := (r >>> 4) % 16

def values (r : ℕ) := (r >>> 8) % 2097152

def deps (r : ℕ) := (r >>> 29) % 8

def premise (r j : ℕ) := (r >>> (32 + 12*j)) % 4096

def first (v t : ℕ) := atSlot v (left t)

def last (v t : ℕ) := atSlot v (right t)

structure Context where
  x : ℕ
  y : ℕ
  n : ℕ
  q : ℕ
  split : ℕ
  d : ℕ
  z : ℕ

def link (c : Context) (i a b ref : ℕ) : Bool :=
  if ref = 255 then remote c.x c.y a b
  else if ref = 254 then same a b (atSlot c.split 0) (atSlot c.split 1)
  else
    let r := step c.z ref
    let v := dir c.q r
    decide (ref < i) && same a b (first v (place r)) (last v (place r))

def exclude (c : Context) (ref : ℕ) : ℕ :=
  if ref = 255 then 2
  else if ref = 254 then low ^^^ (1 <<< c.d)
  else low ^^^ values (step c.z ref)

def linked (c : Context) (i v b : ℕ) : Bool :=
  let t := b % 16
  decide (t < 15) && link c i (first v t) (last v t) (b >>> 4)

def bad (c : Context) (b : ℕ) : ℕ :=
  markRows (b % 16) (exclude c (b >>> 4))

def justified (c : Context) (i : ℕ) : Bool :=
  let r := step c.z i
  let v := dir c.q r
  let ls := (List.range (deps r)).map (premise r)
  decide (r % 16 < c.n) && decide (place r < 15) && ls.all (linked c i v) &&
    covered (hot v) (markRows (place r) (values r) ||| anyBit ls (bad c))

def deduction (c : Context) (n : ℕ) : Bool :=
  decide (0 < n) && (List.range n).all (justified c) && values (step c.z (n-1)) == 0

def branch : ℕ → ℕ → ℕ
  | z, 0 => z
  | z, d+1 => branch (z >>> (8 + 128*(z%256))) d

def proof (x y n q h z d : ℕ) : Bool :=
  let b := branch z d
  deduction ⟨x,y,n,q,h,d,b >>> 8⟩ (b%256)

def run (p w x y n q h z : ℕ) : Bool :=
  (List.range n).all (fun i => good (cells p w) x y (view q i)) &&
    (if h = 0 then proof x y n q h z 0
      else (List.range 21).all (proof x y n q h z))

def accepts (k a : ℕ) : Bool :=
  let p := k >>> 50
  let w := (k >>> 20) % (2^30)
  let x := (k >>> 10) % 1024
  let y := k % 1024
  let n := a % 16
  let v := a >>> 4
  let j := v >>> (61*n)
  run p w x y n (v % (2^(61*n))) (j%1048576) (j >>> 20)

end RankCompetition.NR01.Odd.Ten.Forty.Check
