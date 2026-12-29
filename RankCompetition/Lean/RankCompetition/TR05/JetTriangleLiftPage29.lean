module

public import RankCompetition.TR05.JetTriangleLiftTree

/-!
Check middle-axis lengths 29 through 36.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RankCompetition.TR05.Jet.Triangle.Lift

set_option maxRecDepth 16384 in
set_option maxHeartbeats 30000000 in
theorem panel29 : covers 29 37 :=
  segment (lo:=29) (n:=8) (by decide +kernel)

end RankCompetition.TR05.Jet.Triangle.Lift
