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

theorem group92 : Verified 92 93 := tested (lo:=92) (n:=1) (by decide +kernel)

theorem group93 : Verified 93 94 := tested (lo:=93) (n:=1) (by decide +kernel)

theorem group94 : Verified 94 95 := tested (lo:=94) (n:=1) (by decide +kernel)

theorem group95 : Verified 95 96 := tested (lo:=95) (n:=1) (by decide +kernel)

theorem segment92 : Verified 92 96 :=
  (((group92.join group93).join group94).join group95)

end RankCompetition.TR05.Jet.Edge
