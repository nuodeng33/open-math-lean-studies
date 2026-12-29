module

public import RankCompetition.TR05.JetTwinPages

/-!
Two equal factors of size 311 through 679. No exceptional allocations are needed.
Each allocation is checked with the kernel, including the two integer rounding bounds.
-/

@[expose] public section
set_option autoImplicit false
namespace RankCompetition.TR05.Jet.Twin.Check

set_option maxRecDepth 16384 in
set_option maxHeartbeats 30000000 in
theorem cover311 : rangeOK 311 680 :=
  simple (lo:=311) (n:=369) (by decide +kernel)

end RankCompetition.TR05.Jet.Twin.Check
