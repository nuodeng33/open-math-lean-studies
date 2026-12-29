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

theorem group28 : Verified 28 30 := tested (lo:=28) (n:=2) (by decide +kernel)

theorem group30 : Verified 30 32 := tested (lo:=30) (n:=2) (by decide +kernel)

theorem group32 : Verified 32 34 := tested (lo:=32) (n:=2) (by decide +kernel)

theorem group34 : Verified 34 36 := tested (lo:=34) (n:=2) (by decide +kernel)

theorem group36 : Verified 36 38 := tested (lo:=36) (n:=2) (by decide +kernel)

theorem group38 : Verified 38 40 := tested (lo:=38) (n:=2) (by decide +kernel)

theorem group40 : Verified 40 42 := tested (lo:=40) (n:=2) (by decide +kernel)

theorem group42 : Verified 42 44 := tested (lo:=42) (n:=2) (by decide +kernel)

theorem segment28 : Verified 28 44 :=
  (((((((group28.join group30).join group32).join group34).join group36).join group38).join group40).join group42)

end RankCompetition.TR05.Jet.Edge
