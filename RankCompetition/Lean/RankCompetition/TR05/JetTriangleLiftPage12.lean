module

public import RankCompetition.TR05.JetTriangleLiftTree

/-!
Check middle-axis lengths 12 through 13.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RankCompetition.TR05.Jet.Triangle.Lift

set_option maxRecDepth 16384 in
set_option maxHeartbeats 30000000 in
theorem panel12 : covers 12 14 :=
  segment (lo:=12) (n:=2) (by decide +kernel)

end RankCompetition.TR05.Jet.Triangle.Lift
