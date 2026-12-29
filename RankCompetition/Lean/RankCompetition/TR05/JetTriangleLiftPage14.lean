module

public import RankCompetition.TR05.JetTriangleLiftTree

/-!
Check middle-axis lengths 14 through 14.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RankCompetition.TR05.Jet.Triangle.Lift

set_option maxRecDepth 16384 in
set_option maxHeartbeats 30000000 in
theorem panel14 : covers 14 15 :=
  segment (lo:=14) (n:=1) (by decide +kernel)

end RankCompetition.TR05.Jet.Triangle.Lift
