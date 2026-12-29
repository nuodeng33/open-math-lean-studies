module

public import RankCompetition.TR05.JetTriangleLiftTree

/-!
Check middle-axis lengths 84 through 95.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RankCompetition.TR05.Jet.Triangle.Lift

set_option maxRecDepth 16384 in
set_option maxHeartbeats 30000000 in
theorem panel84 : covers 84 96 :=
  segment (lo:=84) (n:=12) (by decide +kernel)

end RankCompetition.TR05.Jet.Triangle.Lift
