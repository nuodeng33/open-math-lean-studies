module

public import RankCompetition.TR05.JetClusterPackedBase

/-!
A finite list of batch types with 7-bit source and receiver labels, 4-bit lengths and 6-bit multiplicities.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
namespace RankCompetition.TR05.Jet.Cluster.Packed

structure Sheet where
  rows : ℕ
  wires : ℕ
  items : ℕ
  code : ℕ

namespace Sheet
variable (s : Sheet)
def f (i : ℕ) := (s.wires >>> (16*i))%256%s.rows
def g (i : ℕ) := (s.wires >>> (16*i+8))%256%s.rows
def src (t : ℕ) := (s.code >>> (24*t))%128%s.rows
def dst (t : ℕ) := (s.code >>> (24*t+7))%128%s.rows
def len (t : ℕ) := (s.code >>> (24*t+14))%16
def copies (t : ℕ) := (s.code >>> (24*t+18))%64
def mass (t : ℕ) := s.copies t * s.len t
def sq (t : ℕ) := s.copies t * s.len t ^ 2
def inbound (t : ℕ) := if 1 < s.len t then s.mass t else 0
def loss (t : ℕ) := s.copies t * (s.len t - 1)^2

def size := get (packed s.src s.mass s.items)
def charge := get (packed s.src s.sq s.items)
def width := get (packed s.dst s.inbound s.items)
def fee := get (packed s.dst s.loss s.items)

def links (i : ℕ) : Bool :=
  (s.f (s.g i) == i) && (s.g (s.f i) == i) && (s.f i != i)

def enough (a b r i : ℕ) : Bool :=
  let x := s.size i
  let y := s.size (s.g i)
  decide (x ≤ a) && decide (x+y ≤ b) && decide (s.width i ≤ a-x) &&
    decide (r-x+y^2+s.fee i ≤ (a-x)*(b-x)+s.charge (s.g i))

def good (a b t : ℕ) : Bool :=
  let i := s.src t
  let j := s.dst t
  let l := s.len t
  decide (0 < l) && decide (s.size i + 1 ≤ a-s.size (s.f i)+l) &&
    (decide (l ≤ 1) || ((j != i) && (j != s.f i) && decide (l+s.size (s.g j)+s.size j ≤ b)))

def verified (a b r : ℕ) : Bool :=
  decide (0 < s.rows) && (Twin.Check.total s.mass s.items == r) &&
    decide (Twin.Check.total s.copies s.items < r) &&
    decide (r < 65536) && decide (Twin.Check.total s.sq s.items < 65536) &&
    Twin.Check.each s.links s.rows &&
    Twin.Check.each (s.enough a b r) s.rows && Twin.Check.each (s.good a b) s.items

end Sheet

end RankCompetition.TR05.Jet.Cluster.Packed
