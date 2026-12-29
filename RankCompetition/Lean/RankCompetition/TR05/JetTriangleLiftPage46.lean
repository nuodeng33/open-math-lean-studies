module

public import RankCompetition.TR05.JetTriangleLiftTree

/-!
Check middle-axis lengths 46 through 54.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RankCompetition.TR05.Jet.Triangle.Lift

set_option maxRecDepth 16384 in
set_option maxHeartbeats 30000000 in
theorem panel46 : covers 46 55 :=
  segment (lo:=46) (n:=9) (by decide +kernel)

end RankCompetition.TR05.Jet.Triangle.Lift
