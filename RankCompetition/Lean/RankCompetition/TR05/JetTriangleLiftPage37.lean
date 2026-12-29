module

public import RankCompetition.TR05.JetTriangleLiftTree

/-!
Check middle-axis lengths 37 through 45.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RankCompetition.TR05.Jet.Triangle.Lift

set_option maxRecDepth 16384 in
set_option maxHeartbeats 30000000 in
theorem panel37 : covers 37 46 :=
  segment (lo:=37) (n:=9) (by decide +kernel)

end RankCompetition.TR05.Jet.Triangle.Lift
