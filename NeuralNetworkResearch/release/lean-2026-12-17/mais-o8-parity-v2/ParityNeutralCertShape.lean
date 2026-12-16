import Mathlib.Data.Int.Basic

namespace MAIS.CoinLine.Parity.SingleTail.Neutral

structure NeutralStrip where
  a : ℕ
  m : ℕ
  must : ℤ
  may : ℤ
  deriving Repr, DecidableEq

def stripEnd (z : NeutralStrip) : ℕ := z.a+z.m-1

def priceStart (l : ℤ) : ℕ := (max 0 l).toNat
def priceCount (l r : ℤ) : ℕ := (min 827 r+1-max 0 l).toNat

def rect2 (P C a m l n : ℕ) : ℤ :=
  (m:ℤ)*n*(2+(P:ℤ)*(2*(l:ℤ)+n-1)+(C:ℤ)*(2*(a:ℤ)+m-1))

def clippedBox2 (P C : ℕ) (z : NeutralStrip) (l r : ℤ) : ℤ :=
  rect2 P C z.a z.m (priceStart l) (priceCount l r)

def positiveBoxLow (suffix : Bool) (z : NeutralStrip) : ℤ×ℤ :=
  if suffix then (z.must,(z.a:ℤ)-1) else (0,min ((z.a:ℤ)-1) z.must)
def negativeBoxMay (suffix : Bool) (z : NeutralStrip) : ℤ×ℤ :=
  if suffix then (max ((z.a:ℤ)+1) z.may,827) else ((z.a:ℤ)+1,z.may)
def positiveBoxMay (suffix : Bool) (z : NeutralStrip) : ℤ×ℤ :=
  if suffix then (z.may,(stripEnd z:ℤ)-1) else (0,min ((stripEnd z:ℤ)-1) z.may)
def negativeBoxLow (suffix : Bool) (z : NeutralStrip) : ℤ×ℤ :=
  if suffix then (max ((stripEnd z:ℤ)+1) z.must,827) else ((stripEnd z:ℤ)+1,z.must)

def stripLower2 (P C : ℕ) (suffix : Bool) (z : NeutralStrip) : ℤ :=
  let l := positiveBoxLow suffix z
  let r := negativeBoxMay suffix z
  clippedBox2 P C z l.1 l.2-clippedBox2 P C z r.1 r.2

def stripUpper2 (P C : ℕ) (suffix : Bool) (z : NeutralStrip) : ℤ :=
  let l := positiveBoxMay suffix z
  let r := negativeBoxLow suffix z
  clippedBox2 P C z l.1 l.2-clippedBox2 P C z r.1 r.2

end MAIS.CoinLine.Parity.SingleTail.Neutral
