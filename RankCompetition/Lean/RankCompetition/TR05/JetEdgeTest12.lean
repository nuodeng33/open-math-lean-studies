module

public import RankCompetition.TR05.JetEdgeTree

/-!
Finite verification for the indicated middle dimensions.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
namespace RankCompetition.TR05.Jet.Edge

set_option maxHeartbeats 3300000
set_option maxRecDepth 8192

theorem group12 : Verified 12 14 := tested (lo:=12) (n:=2) (by decide +kernel)

theorem group14 : Verified 14 16 := tested (lo:=14) (n:=2) (by decide +kernel)

theorem group16 : Verified 16 18 := tested (lo:=16) (n:=2) (by decide +kernel)

theorem group18 : Verified 18 20 := tested (lo:=18) (n:=2) (by decide +kernel)

theorem group20 : Verified 20 22 := tested (lo:=20) (n:=2) (by decide +kernel)

theorem group22 : Verified 22 24 := tested (lo:=22) (n:=2) (by decide +kernel)

theorem group24 : Verified 24 26 := tested (lo:=24) (n:=2) (by decide +kernel)

theorem group26 : Verified 26 28 := tested (lo:=26) (n:=2) (by decide +kernel)

theorem segment12 : Verified 12 28 :=
  (((((((group12.join group14).join group16).join group18).join group20).join group22).join group24).join group26)

end RankCompetition.TR05.Jet.Edge
