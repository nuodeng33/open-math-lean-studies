module

public import RankCompetition.TR05.JetTriangleLiftTree

/-!
Check middle-axis lengths 18 through 18.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RankCompetition.TR05.Jet.Triangle.Lift

set_option maxRecDepth 16384 in
set_option maxHeartbeats 30000000 in
theorem panel18 : covers 18 19 :=
  segment (lo:=18) (n:=1) (by decide +kernel)

end RankCompetition.TR05.Jet.Triangle.Lift
