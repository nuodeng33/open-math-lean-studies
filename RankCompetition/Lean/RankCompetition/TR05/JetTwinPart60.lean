module

public import RankCompetition.TR05.JetTwinTree

/-!
Check all short-axis branches for common maximum from 60 through 63.
The height and product tests also account for arbitrarily many axes.
-/

@[expose] public section
set_option autoImplicit false
namespace RankCompetition.TR05.Jet.Twin.Test

set_option maxRecDepth 32768 in
set_option maxHeartbeats 30000000 in
theorem part60 : good 60 64 :=
  span (lo:=60) (n:=4) (by decide +kernel)

end RankCompetition.TR05.Jet.Twin.Test
