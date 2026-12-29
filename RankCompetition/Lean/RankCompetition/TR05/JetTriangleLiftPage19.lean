module

public import RankCompetition.TR05.JetTriangleLiftTree

/-!
Check middle-axis lengths 19 through 19.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RankCompetition.TR05.Jet.Triangle.Lift

set_option maxRecDepth 16384 in
set_option maxHeartbeats 30000000 in
theorem panel19 : covers 19 20 :=
  segment (lo:=19) (n:=1) (by decide +kernel)

end RankCompetition.TR05.Jet.Triangle.Lift
