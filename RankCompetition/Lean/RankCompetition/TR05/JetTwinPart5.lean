module

public import RankCompetition.TR05.JetTwinTree

/-!
Check all short-axis branches for common maximum from 5 through 14.
The height and product tests also account for arbitrarily many axes.
-/

@[expose] public section
set_option autoImplicit false
namespace RankCompetition.TR05.Jet.Twin.Test

set_option maxRecDepth 32768 in
set_option maxHeartbeats 30000000 in
theorem part5 : good 5 15 :=
  span (lo:=5) (n:=10) (by decide +kernel)

end RankCompetition.TR05.Jet.Twin.Test
