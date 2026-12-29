module

public import RankCompetition.TR05.JetTriangleLiftTree

/-!
Check middle-axis lengths 74 through 83.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RankCompetition.TR05.Jet.Triangle.Lift

set_option maxRecDepth 16384 in
set_option maxHeartbeats 30000000 in
theorem panel74 : covers 74 84 :=
  segment (lo:=74) (n:=10) (by decide +kernel)

end RankCompetition.TR05.Jet.Triangle.Lift
