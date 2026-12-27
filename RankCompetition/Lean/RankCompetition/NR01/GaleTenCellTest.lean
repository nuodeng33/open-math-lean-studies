module

public import RankCompetition.NR01.GaleTenColumns

/-!
# Incidence and visibility checks for a local direction
-/

@[expose] public section
set_option autoImplicit false
namespace RankCompetition.NR01.Odd.Ten.Forty.Check

open Verify

def allLabels := 2^1024-1

def withoutBit (i : ℕ) := allLabels / (2^(2^i)+1)

/-- The subsets of a ten-label set. -/
def subsets (x : ℕ) :=
  allBit (List.range 10) (fun i => if x.testBit i then allLabels else withoutBit i) allLabels

structure Scan where
  old : ℕ
  removed : ℕ
  none : ℕ
  one : ℕ

def initial : Scan := ⟨0,0,2^512-1,0⟩

def takeCell (a : Scan) (x : ℕ) (b : Bool) : Scan :=
  if b then
    if a.removed.testBit x then a else
    let y := subsets x
    ⟨a.old,a.removed ||| (1 <<< x),minus a.none y,minus a.one y ||| (a.none &&& y)⟩
  else ⟨a.old ||| (1 <<< x),a.removed,a.none,a.one⟩

def scan (p w : ℕ) (s : List ℕ) : Scan :=
  s.foldr (fun i a => takeCell a (core p i) (w.testBit i)) initial

def cells (p w : ℕ) :=
  let a := scan p w (List.range 30)
  ((a.old % 2^512) ||| (a.one <<< 512)) &&& fives

/-- A low-to-high list of six ten-bit active masks. -/
def atSlot (v i : ℕ) : ℕ := (v >>> (10*i)) % 1024

def hot (v : ℕ) : Bool := v.testBit 60

def away (x y : ℕ) : Bool := mass (x &&& y) != 4

def clear (x y a : ℕ) := away a x && away a y

def marked (G x y a : ℕ) : Bool := G.testBit a && a != x && a != y

def simple (G a b c : ℕ) : Bool :=
  let u := a ||| b ||| c
  a != b && a != c && b != c && mass u == 6 &&
    (G &&& subsets u) == ((1 <<< a) ||| (1 <<< b) ||| (1 <<< c))

def direct (a b c e f g : ℕ) : Bool :=
  let k := minus a e
  mass k == 1 && minus b f == k && minus c g == k

def condition (x y a b c : ℕ) (dirty : Bool) : Bool :=
  clear x y b && clear x y c &&
    (clear x y a || (dirty && (away a x || away a y)))

def good (G x y v : ℕ) : Bool :=
  let a := atSlot v 0
  let b := atSlot v 1
  let c := atSlot v 2
  let e := atSlot v 3
  let f := atSlot v 4
  let g := atSlot v 5
  (marked G x y a && marked G x y b && marked G x y c) &&
  (marked G x y e && marked G x y f && marked G x y g) &&
  simple G a b c && direct a b c e f g && condition x y a b c (hot v)

def remote (x y a b : ℕ) : Bool :=
  away a b && (clear x y a || clear x y b)

end RankCompetition.NR01.Odd.Ten.Forty.Check
