module

public import RankCompetition.TR05.JetTriangleLiftTree

/-!
Check middle-axis lengths 15 through 15.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RankCompetition.TR05.Jet.Triangle.Lift

set_option maxRecDepth 16384 in
set_option maxHeartbeats 30000000 in
theorem panel15 : covers 15 16 :=
  segment (lo:=15) (n:=1) (by decide +kernel)

end RankCompetition.TR05.Jet.Triangle.Lift
