import ParityHeaderCore
import ParityNeutralCertShape
namespace MAIS.CoinLine.Parity.SingleTail.Neutral
set_option maxRecDepth 4096

def threshold (p c : ℕ) (r : ℤ) (k : ℕ) : ℤ := (p:ℤ)*denom c - r*((k:ℤ)-c)
def Smin (p c : ℕ) (l u : ℤ) (z : NeutralStrip) : ℤ :=
  min (min (threshold p c l z.a) (threshold p c l (stripEnd z)))
    (min (threshold p c u z.a) (threshold p c u (stripEnd z)))
def Smax (p c : ℕ) (l u : ℤ) (z : NeutralStrip) : ℤ :=
  max (max (threshold p c l z.a) (threshold p c l (stripEnd z)))
    (max (threshold p c u z.a) (threshold p c u (stripEnd z)))
def Tight (s : Bool) (p c n : ℕ) (z : NeutralStrip) : Prop :=
  let lo := Smin p c (lower s p c n) (upper s p c n) z
  let hi := Smax p c (lower s p c n) (upper s p c n) z
  if s then hi < z.must*denom c ∧ (z.may-1)*denom c ≤ lo
  else z.must*denom c < lo ∧ hi ≤ (z.may+1)*denom c

def Tiled : ℕ → List NeutralStrip → Prop
  | a, [] => a=827
  | a, z::zs => z.a=a ∧ 0<z.m ∧ Tiled (a+z.m) zs

def Separates (s : Bool) (p c n : ℕ) (T : List NeutralStrip) : Prop :=
  2*308947*shape p c < 762364076*top2 s p c n +
    308947*(T.map (stripLower2 p c s)).sum ∨
  762364076*top2 s p c n + 308947*(T.map (stripUpper2 p c s)).sum < -(2*308947*shape p c)

structure TableCert (s : Bool) (p c n : ℕ) (T : List NeutralStrip) : Prop where
  tile : Tiled 1 T
  tight : ∀ z∈T, Tight s p c n z
  sep : Separates s p c n T

end MAIS.CoinLine.Parity.SingleTail.Neutral
