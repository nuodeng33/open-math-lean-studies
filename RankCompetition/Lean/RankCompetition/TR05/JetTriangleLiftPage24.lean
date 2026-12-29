module

public import RankCompetition.TR05.JetTriangleLiftTree

/-!
Check middle-axis lengths 24 through 28.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RankCompetition.TR05.Jet.Triangle.Lift

set_option maxRecDepth 16384 in
set_option maxHeartbeats 30000000 in
theorem panel24 : covers 24 29 :=
  segment (lo:=24) (n:=5) (by decide +kernel)

end RankCompetition.TR05.Jet.Triangle.Lift
