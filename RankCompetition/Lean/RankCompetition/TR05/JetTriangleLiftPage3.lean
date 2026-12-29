module

public import RankCompetition.TR05.JetTriangleLiftTree

/-!
Check middle-axis lengths 3 through 11.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RankCompetition.TR05.Jet.Triangle.Lift

set_option maxRecDepth 16384 in
set_option maxHeartbeats 30000000 in
theorem panel3 : covers 3 12 :=
  segment (lo:=3) (n:=9) (by decide +kernel)

end RankCompetition.TR05.Jet.Triangle.Lift
