import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Tactic.NormNum
/-! The finite header and the exact common-denominator slope interval.
s=true means the top active set is a suffix. The outer n=827 case is
handled by the budget, without artificially imposing a finite slope bound. -/
namespace MAIS.CoinLine.Parity.SingleTail.Neutral
set_option maxRecDepth 4096

def stem (s : Bool) (n : ℕ) : ℕ := if s then 1653 - n else n-1
def top2 (s : Bool) (p c n : ℕ) : ℤ :=
  (n:ℤ)*(2+1654*(c:ℤ)+(p:ℤ)*stem s n)
def denom (c : ℕ) : ℤ := (c:ℤ)*(827-(c:ℤ))
def lower (s : Bool) (p c n : ℕ) : ℤ :=
  if s then ((p:ℤ)-827+n)*c else max (((p:ℤ)-n)*c) ((414-(p:ℤ))*(827-(c:ℤ)))
def upper (s : Bool) (p c n : ℕ) : ℤ :=
  if s then min (((p:ℤ)-826+n)*c) ((414-(p:ℤ))*(827-(c:ℤ))) else ((p:ℤ)-n+1)*c
def shape (p c : ℕ) : ℤ := 1+(p:ℤ)*p+(c:ℤ)*c
def budget (s : Bool) (p c n : ℕ) : Prop :=
  762364076*top2 s p c n - 308947*(683102+377072304*(p:ℤ)+188536152*(c:ℤ)) ≤ 2*308947*shape p c

structure Candidate (s : Bool) (p c n : ℕ) : Prop where
  hn : 0<n
  hn' : n≤827
  hc : 1≤c
  hc' : c≤826
  hp : p≤827
  hne : p≠c
  hd : (308947:ℤ) ∣ top2 s p c n
  hb : budget s p c n
  hg : n<827 → lower s p c n < upper s p c n

end MAIS.CoinLine.Parity.SingleTail.Neutral
