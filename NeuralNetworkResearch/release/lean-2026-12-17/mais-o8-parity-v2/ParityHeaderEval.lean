import ParityHeaderCore
/-! Modular enumeration. There are eight regular quotient slots per
orientation and a one-dimensional fallback when the top size absorbs 227. -/
namespace MAIS.CoinLine.Parity.SingleTail.Neutral
set_option maxRecDepth 4096

def wt2 (s : Bool) (p c n : ℕ) := n*(2+1654*c+p*stem s n)
def cheap (s : Bool) (p c n : ℕ) : Bool :=
  decide (1≤c) && decide (c≤826) && (p != c) && (wt2 s p c n % 308947 == 0) &&
  decide (762364076*wt2 s p c n ≤ 308947*(683102+377072304*p+188536152*c)+
    617894*(1+p*p+c*c)) &&
  (decide (827≤n) || if s then decide (827*p+n*c+414*c<414*827+827*c)
    else decide (414*827+n*c<827*p+415*c))

def regPrice (u j : ℕ) := ((308947*j - 2) * (u^825 % 827)) % 827
def regCoin (u j : ℕ) := (308947*j - 2 - regPrice u j*u)/1654
def specialCoin (u p : ℕ) := ((1361*2000 - 2 - p*u)*144)%1361
def atCode (s : Bool) (n j : ℕ) : ℕ×ℕ :=
  let u := stem s n
  if n%227=0 then (j,specialCoin u j) else (regPrice u (j+1),regCoin u (j+1))
def slots (n : ℕ) : ℕ := if n%227=0 then 828 else 8

def sweep (f : Bool → ℕ → ℕ → ℕ → Bool) (s : Bool) (n j : ℕ) : Bool :=
  let pc := atCode s n j
  if cheap s pc.1 pc.2 n then f s pc.1 pc.2 n else true

def row (f : Bool → ℕ → ℕ → ℕ → Bool) (s : Bool) (n : ℕ) : Bool :=
  (List.range' 0 (slots n)).all (sweep f s n)

def rows (f : Bool → ℕ → ℕ → ℕ → Bool) (s : Bool) (a count : ℕ) : Bool :=
  (List.range' a count).all (row f s)

end MAIS.CoinLine.Parity.SingleTail.Neutral
