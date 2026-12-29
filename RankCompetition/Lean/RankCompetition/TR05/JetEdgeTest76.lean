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

theorem group76 : Verified 76 78 := tested (lo:=76) (n:=2) (by decide +kernel)

theorem group78 : Verified 78 80 := tested (lo:=78) (n:=2) (by decide +kernel)

theorem group80 : Verified 80 82 := tested (lo:=80) (n:=2) (by decide +kernel)

theorem group82 : Verified 82 84 := tested (lo:=82) (n:=2) (by decide +kernel)

theorem group84 : Verified 84 86 := tested (lo:=84) (n:=2) (by decide +kernel)

theorem group86 : Verified 86 88 := tested (lo:=86) (n:=2) (by decide +kernel)

theorem group88 : Verified 88 90 := tested (lo:=88) (n:=2) (by decide +kernel)

theorem group90 : Verified 90 92 := tested (lo:=90) (n:=2) (by decide +kernel)

theorem segment76 : Verified 76 92 :=
  (((((((group76.join group78).join group80).join group82).join group84).join group86).join group88).join group90)

end RankCompetition.TR05.Jet.Edge
