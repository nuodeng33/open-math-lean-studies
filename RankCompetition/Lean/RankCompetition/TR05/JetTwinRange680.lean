module

public import RankCompetition.TR05.JetTwinPages

/-!
Two equal factors of size 680 through 1039. No exceptional allocations are needed.
Each allocation is checked with the kernel, including the two integer rounding bounds.
-/

@[expose] public section
set_option autoImplicit false
namespace RankCompetition.TR05.Jet.Twin.Check

set_option maxRecDepth 16384 in
set_option maxHeartbeats 30000000 in
theorem cover680 : rangeOK 680 1040 :=
  simple (lo:=680) (n:=360) (by decide +kernel)

end RankCompetition.TR05.Jet.Twin.Check
