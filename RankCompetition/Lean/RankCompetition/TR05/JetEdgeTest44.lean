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

theorem group44 : Verified 44 46 := tested (lo:=44) (n:=2) (by decide +kernel)

theorem group46 : Verified 46 48 := tested (lo:=46) (n:=2) (by decide +kernel)

theorem group48 : Verified 48 50 := tested (lo:=48) (n:=2) (by decide +kernel)

theorem group50 : Verified 50 52 := tested (lo:=50) (n:=2) (by decide +kernel)

theorem group52 : Verified 52 54 := tested (lo:=52) (n:=2) (by decide +kernel)

theorem group54 : Verified 54 56 := tested (lo:=54) (n:=2) (by decide +kernel)

theorem group56 : Verified 56 58 := tested (lo:=56) (n:=2) (by decide +kernel)

theorem group58 : Verified 58 60 := tested (lo:=58) (n:=2) (by decide +kernel)

theorem segment44 : Verified 44 60 :=
  (((((((group44.join group46).join group48).join group50).join group52).join group54).join group56).join group58)

end RankCompetition.TR05.Jet.Edge
