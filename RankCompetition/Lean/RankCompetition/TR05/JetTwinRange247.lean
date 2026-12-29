module

public import RankCompetition.TR05.JetTwinPages

/-!
Two equal factors of size 247 through 310. No exceptional allocations are needed.
Each allocation is checked with the kernel, including the two integer rounding bounds.
-/

@[expose] public section
set_option autoImplicit false
namespace RankCompetition.TR05.Jet.Twin.Check

set_option maxRecDepth 16384 in
set_option maxHeartbeats 30000000 in
theorem cover247 : rangeOK 247 311 :=
  simple (lo:=247) (n:=64) (by decide +kernel)

end RankCompetition.TR05.Jet.Twin.Check
