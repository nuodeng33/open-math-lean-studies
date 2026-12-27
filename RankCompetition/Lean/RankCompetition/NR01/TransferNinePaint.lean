module

public import RankCompetition.NR01.TransferNineQuad

/-! Propagation of signed minors. Each step uses an
increasing four-set present in the supplied support row.
Three passes suffice for the finite tables used below. -/

@[expose] public section
set_option autoImplicit false
open Finset

namespace RankCompetition.NR01.Odd.Nine.Signs

structure Paint where
  pos : ℕ
  neg : ℕ

namespace Paint

def P (s : Paint) (i j k : Label) := s.pos.testBit (tag i j k)
def N (s : Paint) (i j k : Label) := s.neg.testBit (tag i j k)

def forward (s : Paint) (q : Quad) :=
  s.P q.b q.c q.d || s.N q.a q.c q.d || s.P q.a q.b q.d || s.N q.a q.b q.c

def backward (s : Paint) (q : Quad) :=
  s.N q.b q.c q.d || s.P q.a q.c q.d || s.N q.a q.b q.d || s.P q.a q.b q.c

def rise (x : ℕ) (a b c d e f : Label) := x ||| 2^tag a b c ||| 2^tag d e f

def follow (s : Paint) (q : Quad) : Paint :=
  if s.forward q then
    ⟨rise s.pos q.b q.c q.d q.a q.b q.d,
      rise s.neg q.a q.c q.d q.a q.b q.c⟩
  else if s.backward q then
    ⟨rise s.pos q.a q.c q.d q.a q.b q.c,
      rise s.neg q.b q.c q.d q.a q.b q.d⟩
  else s

def step (s : Paint) (m : ℕ) :=
  let q := decode m
  if q.good ∧ q.number = m then s.follow q else s

def start (L : List ℕ) : Paint :=
  let q := decode (L.headD 0)
  if q.good then ⟨2^tag q.b q.c q.d,0⟩ else ⟨0,0⟩

def run (L : List ℕ) :=
  let go := fun u => L.foldl step u
  go (go (go (start L)))

def piece (block : Bool) (i : Label) : ℕ := if block then 0 else 2^i.val

def left (s : Paint) (q : Quad) :=
  piece (s.N q.b q.c q.d) q.a ||| piece (s.P q.a q.c q.d) q.b |||
  piece (s.N q.a q.b q.d) q.c ||| piece (s.P q.a q.b q.c) q.d

def right (s : Paint) (q : Quad) :=
  piece (s.P q.b q.c q.d) q.a ||| piece (s.N q.a q.c q.d) q.b |||
  piece (s.P q.a q.b q.d) q.c ||| piece (s.N q.a q.b q.c) q.d

def cut (s : Paint) (m : ℕ) :=
  let q := decode m
  if q.good ∧ s.forward q = true ∧ s.backward q = true then
    some (s.left q,s.right q)
  else none

def generated (L : List ℕ) := scan.filterMap (run L).cut

end Paint

end RankCompetition.NR01.Odd.Nine.Signs
