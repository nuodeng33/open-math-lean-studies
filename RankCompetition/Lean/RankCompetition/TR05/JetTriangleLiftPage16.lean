module

public import RankCompetition.TR05.JetTriangleLiftTree

/-!
Check middle-axis lengths 16 through 16.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RankCompetition.TR05.Jet.Triangle.Lift

set_option maxRecDepth 16384 in
set_option maxHeartbeats 30000000 in
theorem panel16 : covers 16 17 :=
  segment (lo:=16) (n:=1) (by decide +kernel)

end RankCompetition.TR05.Jet.Triangle.Lift
