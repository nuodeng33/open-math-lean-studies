module

public import RankCompetition.NR01.GaleRules
public import RankCompetition.NR01.GaleEightMenu

/-! A path search for the two small widths. At each step all surviving
future indices are tested at once in disjoint fields. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Gale.Small

open Bits

def validSmall (m : ℕ) (z : Roster) (q : ℕ) : Bool :=
  decide (m ≤ 9) && valid z q &&
  (List.range 127).all fun r => decide ((column q r ||| column q (128+r)).log2 < m)

namespace Path

def columns (e : Table) := vec 160 32 (fun i => (e i i).second % 2^127)

def conflict (e : Table) (s : Node) (j : ℕ) :=
  rep 160 32 * (s.twice &&& (e s.last j).first % 2^127) &&& columns e

def remaining (e : Table) (s : Node) (j : ℕ) :=
  let x := s.live &&& ((e s.last j).contained ^^^ (2^32-1))
  spread 160 32 (x % 2^32) &&& Bits.clear 160 32 (conflict e s j)

def onward (e : Table) (s : Node) (j : ℕ) : Node :=
  let a := e s.last j
  ⟨j,gather 160 32 (remaining e s j),s.seen ||| a.first,s.twice ||| (s.seen &&& a.second)⟩

end Path

end RankCompetition.NR01.Gale.Small
