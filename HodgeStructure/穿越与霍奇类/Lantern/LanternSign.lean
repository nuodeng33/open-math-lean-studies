import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.List.Basic

namespace Lantern

def width (p : ℕ) := (p-1)/2

def legal (p a b : ℕ) : Bool :=
  0 < a && a < p && 0 < b && b < p && a+b != p

def plus (p a b k : ℕ) : Bool := a*k%p + b*k%p < p

def code (f : ℕ → Bool) (k : ℕ) : ℕ → ℕ
  | 0 => 0
  | m+1 => Nat.bit (f k) (code f (k+1) m)

def vertex (p a b : ℕ) := code (plus p a b) 1 (width p)
def flip (x i : ℕ) := x ^^^ (2^i)

theorem bit (f : ℕ → Bool) (k m i : ℕ) (hi : i < m) :
    (code f k m).testBit i = f (k+i) := by
  induction m generalizing k i with
  | zero => omega
  | succ m ih =>
    cases i with
    | zero => simp [code]
    | succ i =>
      rw [code,Nat.testBit_bit_succ,ih (k+1) i (by omega)]
      congr 1
      omega

theorem read (p a b i : ℕ) (hi : i < width p) :
    (vertex p a b).testBit i = plus p a b (i+1) := by
  rw [vertex,bit _ _ _ _ hi,Nat.add_comm]

theorem change (x i j : ℕ) : (flip x i).testBit j =
    if i=j then !(x.testBit j) else x.testBit j := by
  rw [flip,Nat.testBit_xor,Nat.testBit_two_pow]
  by_cases h : i=j <;> simp [h]

def regular (p a b i : ℕ) : Bool :=
  let r := a*(i+1)%p
  let t := b*(i+1)%p
  let l := if r+t<p then r else p-r
  let m := if r+t<p then t else p-t
  let u := p-l-m
  p != 19 || !(min (min l m) u == 1 && max (max l m) u == 16)

def usable (p a b i : ℕ) :=
  legal p a b && i < width p && regular p a b i

def closed (p : ℕ) (P : ℕ → Prop) : Prop :=
  ∀ a b i, usable p a b i = true →
    (P (vertex p a b) ↔ P (flip (vertex p a b) i))

end Lantern
