module

public import RankCompetition.TR05.JetTwinPages

/-!
Two equal factors of size 1040 through 1399. No exceptional allocations are needed.
Each allocation is checked with the kernel, including the two integer rounding bounds.
-/

@[expose] public section
set_option autoImplicit false
namespace RankCompetition.TR05.Jet.Twin.Check

set_option maxRecDepth 16384 in
set_option maxHeartbeats 30000000 in
theorem cover1040 : rangeOK 1040 1400 :=
  simple (lo:=1040) (n:=360) (by decide +kernel)

end RankCompetition.TR05.Jet.Twin.Check
