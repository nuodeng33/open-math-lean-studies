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

theorem group60 : Verified 60 62 := tested (lo:=60) (n:=2) (by decide +kernel)

theorem group62 : Verified 62 64 := tested (lo:=62) (n:=2) (by decide +kernel)

theorem group64 : Verified 64 66 := tested (lo:=64) (n:=2) (by decide +kernel)

theorem group66 : Verified 66 68 := tested (lo:=66) (n:=2) (by decide +kernel)

theorem group68 : Verified 68 70 := tested (lo:=68) (n:=2) (by decide +kernel)

theorem group70 : Verified 70 72 := tested (lo:=70) (n:=2) (by decide +kernel)

theorem group72 : Verified 72 74 := tested (lo:=72) (n:=2) (by decide +kernel)

theorem group74 : Verified 74 76 := tested (lo:=74) (n:=2) (by decide +kernel)

theorem segment60 : Verified 60 76 :=
  (((((((group60.join group62).join group64).join group66).join group68).join group70).join group72).join group74)

end RankCompetition.TR05.Jet.Edge
